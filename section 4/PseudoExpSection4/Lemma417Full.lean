module

public import PseudoExpSection4.Lemma417Glue

/-!
# Lemma 4.17 from Yin I, Lemma 5.24

The paper's proof: take a `K`-partition `p` of the graph of `f`; each `p⁻¹(d)` is a bijection
definable in the `T_convex`-reduct over `d`; the map `x ↦ (x, p(x, f x))` is relatively unary in
all the coordinates; the claim follows from Yin I, Lemma 5.24 and compactness.

The steps here:
1. a `K`-partition of the graph, with parameters `b` (`Pk.exists_tkFunV`); work over
   `𝕊₁ = 𝕊⟨b⟩`;
2. in each fiber over `d`, Yin I, Lemma 5.24 gives pieces and chains over `𝕊₁ ∪ {d}`, recorded as
   a certificate in families over `𝕊₁` (`Cert.ofData`);
3. compactness: finitely many certificates, valid on definable sets `Dj` of values that cover the
   values of the partition (`exists_finite_subcover`, `firstPiece`);
4. gluing: on each piece, the chain `x ↦ (x, d)`, then the chain of the certificate with the tag
   `d` carried along (`FChain.glue_chain`), then `(y, d) ↦ y`;
5. the parameters `b` are removed: the data over `𝕊⟨b⟩` is a certificate valid at `b`, the
   parameters at which it is valid form an `𝕊`-definable set, which has a point in `𝕊`
   (`exists_mem_of_tkDef`); the certificate at that point gives the data over `𝕊`
   (`Cert.toData`).

* `Hyp4X.lemma417Input_of_yin`: **Lemma 4.17**, in the form `Lemma417Input`.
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

/-- **Lemma 4.17** (from Yin I, Lemma 5.24): a definable bijection `f : A → B` between sets in
`VF^k × KΔ^m`, `VF^k × KΔ^{m'}` (`k ≥ 1`) is, on the pieces of a definable finite partition of
`A`, a composition of relatively unary bijections. -/
theorem Hyp4X.lemma417Input_of_yin (H : D.Hyp4X S) (hY4 : YinLemma524 D) :
    Lemma417Input D S := by
  intro n₀ m m' A B f hA hB hKA hKB hf hfb
  classical
  have hS0 : (0 : M) ∈ S := zero_mem_of_closed H.closed
  -- 1. a `K`-partition of the graph
  have hG : D.TKDef S (graphOn A f) := tkDef_graphOn hA hf
  obtain ⟨A0, hA0, hA0S, hA0d⟩ := exists_finite_params hG
  obtain ⟨Pk, hPkc⟩ := exists_kPartition_of_definable D H.tconvex H.res H.val hA0 hA0d
  obtain ⟨B0, hB0, hp⟩ := Pk.exists_tkFunV
  obtain ⟨k', b, rfl⟩ : ∃ (k' : ℕ) (b : Fin k' → M), Set.range b = B0 := by
    have := hB0.fintype
    refine ⟨Fintype.card B0, fun i => ((Fintype.equivFin B0).symm i).1, ?_⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact ((Fintype.equivFin B0).symm i).2
    · intro hx; exact ⟨Fintype.equivFin B0 ⟨x, hx⟩, by simp⟩
  set S₁ := tkClosure D (S ∪ Set.range b) with hS₁
  let H₁ : D.Hyp4X S₁ := H.change (Set.finite_range b)
  have hSS₁ : S ⊆ S₁ := subset_tkClosure_left
  have hbS₁ : Set.range b ⊆ S₁ := fun _ h => subset_tkClosure _ (Or.inr h)
  have hS0₁ : (0 : M) ∈ S₁ := hSS₁ hS0
  obtain ⟨g, hg, hgb, hgf⟩ := tkFunV_invOn hA hB hS0 hf hfb
  have hfg : ∀ y ∈ B, f (g y) = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hfb.surjOn hy
    rw [hgf x hx]
  let qA : (Fin (n₀ + 1 + m) → M) → (Fin Pk.m → M) := fun x => Pk.p (Fin.append x (f x))
  let qB : (Fin (n₀ + 1 + m') → M) → (Fin Pk.m → M) := fun y => Pk.p (Fin.append (g y) y)
  have hqA : D.TKFunV S₁ qA := ((tkFunV_append_self hf).mono' hSS₁).comp (hp.mono' hbS₁)
  -- the fibers and the values
  let Afam : Set (Fin Pk.m ⊕ Fin (n₀ + 1 + m) → M) :=
    {v | v ∘ Sum.inr ∈ A ∧ qA (v ∘ Sum.inr) = v ∘ Sum.inl}
  have hAfam : D.TKDef S₁ Afam :=
    ((hA.mono hSS₁).preimage_comp Sum.inr).inter
      (tkDef_eqV ((tkFunV_comp_map (D := D) (P := S₁) Sum.inr).comp hqA) (tkFunV_comp_map _))
  have hmemA : ∀ d x, x ∈ fib Afam d ↔ x ∈ A ∧ qA x = d := fun d x => Iff.rfl
  set Dset := qA '' A with hDsetdef
  have hDset : D.TKDef S₁ Dset := tkDef_image (hA.mono hSS₁) hqA
  have hDK : ∀ d ∈ Dset, ∀ i, d i ∈ D.KΔ := by
    rintro _ ⟨x, -, rfl⟩ i; exact Pk.mem _ i
  -- 2. certificates in the fibers
  have hcert : ∀ d ∈ Dset, ∃ c : Cert M Pk.m (n₀ + 1) m m', c.Def D S₁ ∧
      c.Valid D d (fib Afam d) f := by
    intro d _
    have hdP : ∀ i, d i ∈ S₁ ∪ Set.range d := fun i => Or.inr ⟨i, rfl⟩
    have hS₁P : S₁ ⊆ S₁ ∪ Set.range d := Set.subset_union_left
    have hγ : ∃ p ∈ S₁ ∪ Set.range d, p ≠ 0 ∧ |D.vv p| ≠ 1 := by
      obtain ⟨s, hs, h0, h1⟩ := H.gamma
      exact ⟨s, hS₁P (hSS₁ hs), h0, h1⟩
    set Ad : Set (Fin (n₀ + 1 + m) → M) := fib Afam d with hAd
    set Bd : Set (Fin (n₀ + 1 + m') → M) := {y | y ∈ B ∧ qB y = d} with hBd
    set Gd := {z | z ∈ graphOn A f ∧ Pk.p z = d} with hGd
    have hGdc : D.CDefOn (S₁ ∪ Set.range d) Gd := (Pk.cDefOn_slice d).mono (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hdP _
      · exact hS₁P (hSS₁ (hA0S (hPkc ⟨i, rfl⟩))))
    have hmemG : ∀ z ∈ graphOn A f, Fin.append (fun i => z (Fin.castAdd (n₀ + 1 + m') i))
        (f fun i => z (Fin.castAdd (n₀ + 1 + m') i)) = z := by
      intro z hz
      rw [← hz.2]
      exact split_append z
    have hAdc : D.CDefOn (S₁ ∪ Set.range d) Ad := by
      refine (hGdc.image_comp (Fin.castAdd (n₀ + 1 + m'))).congr ?_
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, hGd, hAd, hmemA]
      constructor
      · rintro ⟨z, ⟨hz, hpz⟩, rfl⟩
        exact ⟨hz.1, (congrArg Pk.p (hmemG z hz)).trans hpz⟩
      · rintro ⟨hx, hqx⟩
        refine ⟨Fin.append x (f x), ⟨⟨by simpa using hx, by funext j; simp⟩, hqx⟩, ?_⟩
        funext i; simp
    have hBdc : D.CDefOn (S₁ ∪ Set.range d) Bd := by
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
      simp only [graphOn, hAd, hGd, hmemA, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, hz3⟩
        refine ⟨⟨hz1, hz3⟩, ?_⟩
        have : Fin.append (fun i => z (Fin.castAdd (n₀ + 1 + m') i))
            (f fun i => z (Fin.castAdd (n₀ + 1 + m') i)) = z := by
          rw [← hz3]; exact split_append z
        rw [← hz2]; exact congrArg Pk.p this.symm
      · rintro ⟨⟨hz1, hz3⟩, hpz⟩
        exact ⟨⟨hz1, (congrArg Pk.p (hmemG z ⟨hz1, hz3⟩)).trans hpz⟩, hz3⟩
    have hfd : Set.BijOn f Ad Bd := by
      refine ⟨fun x hx => ⟨hfb.mapsTo hx.1, ?_⟩, hfb.injOn.mono fun x hx => hx.1,
        fun y hy => ?_⟩
      · show Pk.p (Fin.append (g (f x)) (f x)) = d
        rw [hgf x hx.1]; exact hx.2
      · refine ⟨g y, ⟨hgb.mapsTo hy.1, ?_⟩, hfg y hy.1⟩
        show Pk.p (Fin.append (g y) (f (g y))) = d
        rw [hfg y hy.1]; exact hy.2
    have hKAd : D.KTail Ad := fun a t ht => hKA a t ht.1
    have hKBd : D.KTail Bd := fun a t ht => hKB a t ht.1
    obtain ⟨r, Q, hQ, hdisj, hU, hch⟩ := hY4 (S₁ ∪ Set.range d) hγ Ad Bd f hAdc hBdc hKAd hKBd
      (hGraph ▸ hGdc) hfd
    exact Cert.ofData hS0₁ d Q hQ hdisj hU hch
  -- 3. compactness
  let ι := {c : Cert M Pk.m (n₀ + 1) m m' // c.Def D S₁}
  let V : ι → Set (Fin Pk.m → M) := fun c => Dset ∩ {d | c.1.Valid D d (fib Afam d) f}
  have hV : ∀ c : ι, D.TKDef S₁ (V c) := fun c =>
    hDset.inter (c.1.tkDef_valid c.2 hAfam (hf.mono' hSS₁))
  have hcov : Dset ⊆ ⋃ c : ι, V c := by
    intro d hd
    obtain ⟨c, hcD, hcV⟩ := hcert d hd
    exact Set.mem_iUnion.mpr ⟨⟨c, hcD⟩, hd, hcV⟩
  obtain ⟨s, hs⟩ := (letI := D.toLTKStructure; exists_finite_subcover H₁.sat H₁.card hDset hV hcov)
  let es := s.equivFin
  let cs : Fin s.card → ι := fun j => (es.symm j).1
  let Wj : Fin s.card → Set (Fin Pk.m → M) := fun j => V (cs j)
  have hW : ∀ j, D.TKDef S₁ (Wj j) := fun j => hV _
  have hcovW : ∀ d ∈ Dset, ∃ j, d ∈ Wj j := by
    intro d hd
    have := hs hd
    simp only [Set.mem_iUnion] at this
    obtain ⟨c, hc, hdc⟩ := this
    refine ⟨es ⟨c, hc⟩, ?_⟩
    simp only [Wj, cs, Equiv.symm_apply_apply]
    exact hdc
  let Dj : Fin s.card → Set (Fin Pk.m → M) := fun j => firstPiece Wj j
  have hDj : ∀ j, D.TKDef S₁ (Dj j) := fun j => tkDef_firstPiece hW j
  have hDjV : ∀ j, ∀ d ∈ Dj j, d ∈ Dset ∧ (cs j).1.Valid D d (fib Afam d) f := fun j d hd =>
    firstPiece_subset Wj j hd
  -- 4. the pieces and the glued chains
  let σT := Σ j : Fin s.card, Fin (cs j).1.r
  let Pσ : σT → Set (Fin (n₀ + 1 + m) → M) := fun σ =>
    {x | x ∈ A ∧ qA x ∈ Dj σ.1 ∧ (Sum.elim (qA x) x : Fin Pk.m ⊕ Fin (n₀ + 1 + m) → M) ∈
      (cs σ.1).1.Q σ.2}
  have hqx : D.TKFunV S₁ fun x : Fin (n₀ + 1 + m) → M =>
      (Sum.elim (qA x) x : Fin Pk.m ⊕ Fin (n₀ + 1 + m) → M) := by
    refine tkFunV_of_coords fun q => ?_
    rcases q with i | j
    · exact hqA.coord i
    · exact tkFun1_var j
  have hPσ : ∀ σ, D.TKDef S₁ (Pσ σ) := fun σ =>
    (hA.mono hSS₁).inter ((hqA.preimage (hDj σ.1)).inter (hqx.preimage ((cs σ.1).2 σ.2).1))
  -- the pieces of a certificate lie in the fiber
  have hpieceA : ∀ j (t : Fin (cs j).1.r), ∀ d ∈ Dj j, ∀ x ∈ fib ((cs j).1.Q t) d,
      x ∈ A ∧ qA x = d := by
    intro j t d hd x hx
    have h1 : x ∈ ⋃ t, fib ((cs j).1.Q t) d := Set.mem_iUnion.mpr ⟨t, hx⟩
    rw [(hDjV j d hd).2.2.1] at h1
    exact h1
  have hchain : ∀ σ, ∃ G, RUChainV D S₁ (n₀ + 1) m m' (Pσ σ) (f '' Pσ σ) G ∧
      Set.EqOn G f (Pσ σ) := by
    rintro ⟨j, t⟩
    have hcD := (cs j).2
    have hvalid : ∀ d ∈ Dj j, (cs j).1.Valid D d (fib Afam d) f := fun d hd => (hDjV j d hd).2
    have hglue := FChain.glue_chain ((cs j).1.ch t) (hcD t).2 (hcD t).1 (hDj j)
      (fun d hd => hDK d (hDjV j d hd).1) (fun d hd => ⟨((hvalid d hd).2.2 t).1,
        fun x hx l => tail_mem_KΔ' hKA (hpieceA j t d hd x hx).1 l⟩)
    -- the first step: `x ↦ (x, qA x)`
    have hstep0 : D.RelUnaryV S₁ (0 : Fin (n₀ + 1)) (Pσ ⟨j, t⟩) (glueSet ((cs j).1.Q t) (Dj j))
        (appTail qA) := by
      refine ⟨hPσ _, tkDef_glueSet (hcD t).1 (hDj j), fun a z hz => hKA a z hz.1,
        kTail_glueSet (fun d hd => hDK d (hDjV j d hd).1)
          (fun d hd x hx l => tail_mem_KΔ' hKA (hpieceA j t d hd x hx).1 l),
        tkFunV_appTail hqA, ⟨fun x hx => ?_, (appTail_injective qA).injOn, fun z hz => ?_⟩,
        fun x _ i _ => appTail_castAdd qA x i⟩
      · show appTail (fun _ => qA x) x ∈ glueSet ((cs j).1.Q t) (Dj j)
        exact mem_glueSet.mpr ⟨hx.2.1, hx.2.2⟩
      · obtain ⟨hzD, hzX⟩ := hz
        have hy := hpieceA j t _ hzD _ hzX
        refine ⟨dropOf z, ⟨hy.1, by rw [hy.2]; exact hzD, by rw [hy.2]; exact hzX⟩, ?_⟩
        show appTail (fun _ => qA (dropOf z)) (dropOf z) = z
        rw [hy.2]; exact appTail_tag_drop z
    -- the last step: `(y, d) ↦ y`
    have hend : ∀ d ∈ Dj j, fib (((cs j).1.ch t).endFam ((cs j).1.Q t)) d = f '' fib ((cs j).1.Q t) d := by
      intro d hd
      rw [FChain.fib_endFam]
      exact Set.image_congr fun x hx => ((hvalid d hd).2.2 t).2 x hx
    have hstep1 : D.RelUnaryV S₁ (0 : Fin (n₀ + 1)) (glueSet (((cs j).1.ch t).endFam ((cs j).1.Q t)) (Dj j))
        (f '' Pσ ⟨j, t⟩) dropOf := by
      refine ⟨tkDef_glueSet (FChain.tkDef_endFam ((cs j).1.ch t) (hcD t).2 (hcD t).1) (hDj j),
        tkDef_image (hPσ _) (hf.mono' hSS₁),
        kTail_glueSet (fun d hd => hDK d (hDjV j d hd).1) (fun d hd y hy l => by
          rw [hend d hd] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact tail_mem_KΔ' hKB (hfb.mapsTo (hpieceA j t d hd x hx).1) l),
        fun a z hz => by
          obtain ⟨x, hx, hxe⟩ := hz
          refine hKB a z ?_
          show Fin.append a z ∈ B
          rw [← hxe]; exact hfb.mapsTo hx.1,
        tkFunV_dropOf, ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun y hy => ?_⟩,
        fun z _ i _ => by simp [dropOf]⟩
      · obtain ⟨hzD, hzX⟩ := hz
        rw [hend _ hzD] at hzX
        obtain ⟨x, hx, hxe⟩ := hzX
        have hxA := hpieceA j t _ hzD x hx
        refine ⟨x, ⟨hxA.1, by rw [hxA.2]; exact hzD, by rw [hxA.2]; exact hx⟩, hxe⟩
      · obtain ⟨hzD, hzX⟩ := hz
        obtain ⟨hzD', hzX'⟩ := hz'
        rw [hend _ hzD] at hzX
        rw [hend _ hzD'] at hzX'
        obtain ⟨x, hx, hxe⟩ := hzX
        obtain ⟨x', hx', hxe'⟩ := hzX'
        have hxA := hpieceA j t _ hzD x hx
        have hxA' := hpieceA j t _ hzD' x' hx'
        have hxx : x = x' := hfb.injOn hxA.1 hxA'.1 (by rw [hxe, hxe', e])
        have ht : tagOf z = tagOf z' := by rw [← hxA.2, ← hxA'.2, hxx]
        rw [← appTail_tag_drop z, ← appTail_tag_drop z', ht, e]
      · obtain ⟨x, hx, rfl⟩ := hy
        refine ⟨appTail (fun _ => qA x) (f x), mem_glueSet.mpr ⟨hx.2.1, ?_⟩, dropOf_appTail _ _⟩
        rw [hend _ hx.2.1]
        exact ⟨x, hx.2.2, rfl⟩
    refine ⟨(dropOf ∘ ((cs j).1.ch t).glueMap) ∘ appTail qA,
      RUChainV.cons hstep0 (RUChainV.snoc hglue hstep1), fun x hx => ?_⟩
    show dropOf (((cs j).1.ch t).glueMap (appTail (fun _ => qA x) x)) = f x
    simp only [FChain.glueMap, tagOf_appTail, dropOf_appTail]
    exact ((hvalid _ hx.2.1).2.2 t).2 x hx.2.2
  have hdisjσ : Pairwise fun σ σ' => Disjoint (Pσ σ) (Pσ σ') := by
    rintro ⟨j, t⟩ ⟨j', t'⟩ hne
    refine Set.disjoint_left.2 fun x hx hx' => hne ?_
    have hjj : j = j' := firstPiece_disjoint hx.2.1 hx'.2.1
    subst hjj
    have htt : t = t' := by
      by_contra htt
      exact Set.disjoint_left.1 ((hDjV j _ hx.2.1).2.1 htt) hx.2.2 hx'.2.2
    rw [htt]
  have hUσ : (⋃ σ, Pσ σ) = A := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, hx⟩; exact hx.1
    · intro hx
      have hd : qA x ∈ Dset := ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := exists_firstPiece (hcovW _ hd)
      have h1 : x ∈ fib Afam (qA x) := ⟨hx, rfl⟩
      rw [← (hDjV j _ hj).2.2.1] at h1
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 h1
      exact ⟨⟨j, t⟩, hx, hj, ht⟩
  -- the data over `𝕊₁`, indexed by `Fin r`
  let e := Fintype.equivFin σT
  let P' : Fin (Fintype.card σT) → Set (Fin (n₀ + 1 + m) → M) := fun t => Pσ (e.symm t)
  have hdisj' : Pairwise fun s t => Disjoint (P' s) (P' t) := fun s t hst =>
    hdisjσ (e.symm.injective.ne hst)
  have hU' : (⋃ t, P' t) = A := by
    refine Eq.trans ?_ hUσ
    ext x
    simp only [Set.mem_iUnion, P']
    exact ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨σ, h⟩ => ⟨e σ, by simpa using h⟩⟩
  -- 5. removing the parameters `b`
  obtain ⟨cert, hcD, hcV⟩ := Cert.ofData (k := k') hS0 b P'
    (fun t => tkDef_of_tkClosure (hPσ _)) hdisj' hU' (fun t => by
      obtain ⟨G, hG, hGf⟩ := hchain (e.symm t)
      exact ⟨G, hG.ofClosure, hGf⟩)
  let Afam' : Set (Fin k' ⊕ Fin (n₀ + 1 + m) → M) := {v | v ∘ Sum.inr ∈ A}
  have hAfam' : D.TKDef S Afam' := hA.preimage_comp Sum.inr
  have hV' := cert.tkDef_valid hcD hAfam' hf
  obtain ⟨b', hb'V, hb'S⟩ := exists_mem_of_tkDef H.tconvex H.res H.val H.closed hS0 hV'
    ⟨b, hcV⟩
  obtain ⟨hQ', hdisj'', hU'', hch''⟩ := cert.toData hcD hb'S hKA hb'V
  exact ⟨cert.r, fun t => fib (cert.Q t) b', hQ', hdisj'', hU'', hch''⟩

/-- Proposition 4.25's statement `BijInv` along the paper's route: Lemma 4.17 (from Yin I,
Lemma 5.24) and Lemma 4.23 (from Yin I, Lemma 5.26). -/
theorem Hyp4X.bijInv_of_lemmas_yin (H : D.Hyp4X S) (hF : VdDFamily H.vdd) (hY4 : YinLemma524 D)
    (hY6 : YinLemma526 D H.vdd) : H.BijInv :=
  H.bijInv_of_lemma417 hF (H.lemma423Input_of_yin hF hY6) (H.lemma417Input_of_yin hY4)

end TKVFModel

end PseudoExp.Section2
