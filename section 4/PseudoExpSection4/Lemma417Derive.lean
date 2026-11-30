module

public import PseudoExpSection4.Lemma423Derive

/-!
# Proposition 4.25 from Yin I, Lemma 5.24

The paper derives Lemma 4.17 from [Yin I, Lemma 5.24] by a `K`-partition of the graph of the
bijection and compactness, and uses Lemma 4.17 for Proposition 4.25 through the statement that
standard contractions of definably bijective sets have the same class (`Hyp4X.BijInv`).

Here that statement is derived directly: for a definable bijection `f : A → B`, take a
`K`-partition `p` of its graph and append `p(x, f(x))` to the points of `A` (and the corresponding
value to the points of `B`); this does not change the classes (`contrVal_appTail`). The classes
are glued over the values `d` of `p` (`glue_slices`). Over each `d` the bijection
`f : A_d → B_d` and the sets are definable in the `T_convex`-reduct (`KPartition.cDefOn_slice`),
so Yin I, Lemma 5.24 cuts `A_d` into pieces on which `f` is a composition of relatively unary
bijections, and `contrVal_eq_of_pieces` compares the classes.

* `Hyp4X.bijInv_of_yin`: standard contractions of definably bijective sets have the same class.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

theorem tkDef_graphOn {a b : ℕ} {A : Set (Fin a → M)} (hA : D.TKDef S A)
    {f : (Fin a → M) → (Fin b → M)} (hf : D.TKFunV S f) : D.TKDef S (graphOn A f) :=
  ((tkFunV_comp_map (D := D) (P := S) (Fin.castAdd b)).preimage hA).inter
    (tkDef_eqV (tkFunV_comp_map (D := D) (P := S) (Fin.natAdd a))
      ((tkFunV_comp_map (D := D) (P := S) (Fin.castAdd b)).comp hf))

theorem tkFunV_append_self {P : Set M} {a b : ℕ} {f : (Fin a → M) → (Fin b → M)}
    (hf : D.TKFunV P f) : D.TKFunV P fun x => (Fin.append x (f x) : Fin (a + b) → M) := by
  refine tkFunV_of_coords fun z => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [Fin.append_left]; exact tkFun1_var _
  · simp only [Fin.append_right]; exact hf.coord j

theorem tkFunV_append_self' {P : Set M} {a b : ℕ} {g : (Fin b → M) → (Fin a → M)}
    (hg : D.TKFunV P g) : D.TKFunV P fun y => (Fin.append (g y) y : Fin (a + b) → M) := by
  refine tkFunV_of_coords fun z => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [Fin.append_left]; exact hg.coord i
  · simp only [Fin.append_right]; exact tkFun1_var _

/-- **Standard contractions of definably bijective sets have the same class** (from Yin I,
Lemmas 5.24 and 5.26). -/
theorem Hyp4X.bijInv_of_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) : H.BijInv := by
  intro n₀ m m' A B hA hB hKA hKB f hf hfb c c' hc hc'
  -- a `K`-partition of the graph of `f`
  have hG : D.TKDef S (graphOn A f) := tkDef_graphOn hA hf
  obtain ⟨A0, hA0, hA0S, hA0d⟩ := exists_finite_params hG
  obtain ⟨Pk, hPkc⟩ := exists_kPartition_of_definable D H.tconvex H.res H.val hA0 hA0d
  obtain ⟨B0, hB0, hp⟩ := Pk.exists_tkFunV
  let H₁ := H.change hB0
  have hF₁ : VdDFamily H₁.vdd := hF
  have hSS₁ : S ⊆ tkClosure D (S ∪ B0) := subset_tkClosure_left
  have hB0S₁ : B0 ⊆ tkClosure D (S ∪ B0) := fun _ h => subset_tkClosure _ (Or.inr h)
  have hS0 : (0 : M) ∈ S := zero_mem_of_closed H.closed
  obtain ⟨g, hg, hgb, hgf⟩ := tkFunV_invOn hA hB hS0 hf hfb
  have hfg : ∀ y ∈ B, f (g y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hfb.surjOn hy
    rw [hgf x hx]
  -- the value of the partition, read on `A` and on `B`
  let qA : (Fin (n₀ + 1 + m) → M) → (Fin Pk.m → M) := fun x => Pk.p (Fin.append x (f x))
  let qB : (Fin (n₀ + 1 + m') → M) → (Fin Pk.m → M) := fun y => Pk.p (Fin.append (g y) y)
  have hqA : D.TKFunV (tkClosure D (S ∪ B0)) qA :=
    ((tkFunV_append_self hf).mono' hSS₁).comp (hp.mono' hB0S₁)
  have hqB : D.TKFunV (tkClosure D (S ∪ B0)) qB :=
    ((tkFunV_append_self' hg).mono' hSS₁).comp (hp.mono' hB0S₁)
  have hAp : D.TKDef (tkClosure D (S ∪ B0)) (appTail qA '' A) :=
    tkDef_image (hA.mono hSS₁) (tkFunV_appTail hqA)
  have hBp : D.TKDef (tkClosure D (S ∪ B0)) (appTail qB '' B) :=
    tkDef_image (hB.mono hSS₁) (tkFunV_appTail hqB)
  have hKAp : D.KTail (appTail qA '' A) := kTail_appTail hKA fun x _ i => Pk.mem _ i
  have hKBp : D.KTail (appTail qB '' B) := kTail_appTail hKB fun y _ i => Pk.mem _ i
  obtain ⟨e, he⟩ := H₁.exists_contrVal (n₀ + 1)
    ((∅ : Finset (Fin m)).map (Fin.castAddEmb Pk.m)) hAp hKAp
  obtain ⟨e', he'⟩ := H₁.exists_contrVal (n₀ + 1)
    ((∅ : Finset (Fin m')).map (Fin.castAddEmb Pk.m)) hBp hKBp
  have e1 : c = e := H₁.contrVal_appTail hF₁ (hA.mono hSS₁) hKA hqA (fun x _ i => Pk.mem _ i)
    (hc.mono hSS₁) he
  have e2 : c' = e' := H₁.contrVal_appTail hF₁ (hB.mono hSS₁) hKB hqB (fun y _ i => Pk.mem _ i)
    (hc'.mono hSS₁) he'
  rw [e1, e2]
  -- glue over the values of the partition
  refine H₁.glue_slices hF₁ (fun i : Fin Pk.m => Fin.natAdd m i)
    (fun i : Fin Pk.m => Fin.natAdd m' i) hAp hBp hKAp hKBp (fun d c₁ c₂ h₁ h₂ => ?_) he he'
  rw [sliceJ_appTail] at h₁ h₂
  set S₂ := tkClosure D (tkClosure D (S ∪ B0) ∪ Set.range d)
  let H₂ : D.Hyp4X S₂ := H₁.change (Set.finite_range d)
  have hF₂ : VdDFamily H₂.vdd := hF
  have hY6₂ : YinLemma526 D H₂.vdd := hY6
  have hdS₂ : ∀ i, d i ∈ S₂ := fun i => subset_tkClosure _ (Or.inr ⟨i, rfl⟩)
  have hS₁S₂ : tkClosure D (S ∪ B0) ⊆ S₂ := fun _ h => subset_tkClosure _ (Or.inl h)
  have hSS₂ : S ⊆ S₂ := hSS₁.trans hS₁S₂
  -- the fibers over `d`
  set Ad : Set (Fin (n₀ + 1 + m) → M) := {x | x ∈ A ∧ qA x = d} with hAd
  set Bd : Set (Fin (n₀ + 1 + m') → M) := {y | y ∈ B ∧ qB y = d} with hBd
  set Gd := {z | z ∈ graphOn A f ∧ Pk.p z = d} with hGd
  have hGdc : D.CDefOn S₂ Gd := (Pk.cDefOn_slice d).mono (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hdS₂ _
    · exact hSS₂ (hA0S (hPkc ⟨i, rfl⟩)))
  have hmemG : ∀ z ∈ graphOn A f, Fin.append (fun i => z (Fin.castAdd (n₀ + 1 + m') i))
      (f fun i => z (Fin.castAdd (n₀ + 1 + m') i)) = z := by
    intro z hz
    rw [← hz.2]
    exact split_append z
  have hAdc : D.CDefOn S₂ Ad := by
    refine (hGdc.image_comp (Fin.castAdd (n₀ + 1 + m'))).congr ?_
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, hGd, hAd]
    constructor
    · rintro ⟨z, ⟨hz, hpz⟩, rfl⟩
      exact ⟨hz.1, (congrArg Pk.p (hmemG z hz)).trans hpz⟩
    · rintro ⟨hx, hqx⟩
      refine ⟨Fin.append x (f x), ⟨⟨by simpa using hx, by funext j; simp⟩, hqx⟩, ?_⟩
      funext i; simp
  have hBdc : D.CDefOn S₂ Bd := by
    refine (hGdc.image_comp (Fin.natAdd (n₀ + 1 + m))).congr ?_
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, hGd, hBd]
    constructor
    · rintro ⟨z, ⟨hz, hpz⟩, rfl⟩
      have hy : (z ∘ Fin.natAdd (n₀ + 1 + m)) = f fun i => z (Fin.castAdd (n₀ + 1 + m') i) :=
        hz.2
      refine ⟨by rw [hy]; exact hfb.mapsTo hz.1, ?_⟩
      show Pk.p (Fin.append (g _) _) = d
      rw [hy, hgf _ hz.1, hmemG z hz]; exact hpz
    · rintro ⟨hy, hqy⟩
      refine ⟨Fin.append (g y) y, ⟨⟨by simpa using hgb.mapsTo hy, ?_⟩, hqy⟩, ?_⟩
      · funext j; simp [hfg y hy]
      · funext j; simp
  have hGraph : graphOn Ad f = Gd := by
    ext z
    simp only [graphOn, hAd, hGd, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hz3⟩
      refine ⟨⟨hz1, hz3⟩, ?_⟩
      have : Fin.append (fun i => z (Fin.castAdd (n₀ + 1 + m') i))
          (f fun i => z (Fin.castAdd (n₀ + 1 + m') i)) = z := by rw [← hz3]; exact split_append z
      rw [← hz2]; exact congrArg Pk.p this.symm
    · rintro ⟨⟨hz1, hz3⟩, hpz⟩
      exact ⟨⟨hz1, (congrArg Pk.p (hmemG z ⟨hz1, hz3⟩)).trans hpz⟩, hz3⟩
  have hfd : Set.BijOn f Ad Bd := by
    refine ⟨fun x hx => ⟨hfb.mapsTo hx.1, ?_⟩, hfb.injOn.mono fun x hx => hx.1, fun y hy => ?_⟩
    · show Pk.p (Fin.append (g (f x)) (f x)) = d
      rw [hgf x hx.1]; exact hx.2
    · refine ⟨g y, ⟨hgb.mapsTo hy.1, ?_⟩, hfg y hy.1⟩
      show Pk.p (Fin.append (g y) (f (g y))) = d
      rw [hfg y hy.1]; exact hy.2
  have hKAd : D.KTail Ad := fun a t ht => hKA a t ht.1
  have hKBd : D.KTail Bd := fun a t ht => hKB a t ht.1
  -- Yin I, Lemma 5.24 in the fiber
  obtain ⟨r, Q, hQ, hdisj, hU, hch⟩ := hY4 S₂ H₂.gamma Ad Bd f hAdc hBdc hKAd hKBd
    (hGraph ▸ hGdc) hfd
  obtain ⟨k₁, hk₁⟩ := H₂.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m)) hAdc.tkDef hKAd
  obtain ⟨k₂, hk₂⟩ := H₂.exists_contrVal (n₀ + 1) (∅ : Finset (Fin m')) hBdc.tkDef hKBd
  have ek : k₁ = k₂ := H₂.contrVal_eq_of_pieces hF₂ (H₂.lemma423Input_of_yin hF₂ hY6₂)
    hBdc.tkDef hKAd hKBd (hf.mono' hSS₂) hfd Q (fun t => hQ t) hdisj hU hch hk₁ hk₂
  have hpd : ∀ {k : ℕ}, D.TKFunV S₂ fun _ : Fin k → M => d :=
    tkFunV_of_coords fun i => tkFun1_const (hdS₂ i)
  have f1 : k₁ = c₁ := H₂.contrVal_appTail hF₂ hAdc.tkDef hKAd (p := fun _ => d) hpd
    (fun x hx i => by rw [← hx.2]; exact Pk.mem _ i) hk₁ h₁
  have f2 : k₂ = c₂ := H₂.contrVal_appTail hF₂ hBdc.tkDef hKBd (p := fun _ => d) hpd
    (fun y hy i => by rw [← hy.2]; exact Pk.mem _ i) hk₂ h₂
  rw [← f1, ← f2, ek]

end TKVFModel

end PseudoExp.Section2
