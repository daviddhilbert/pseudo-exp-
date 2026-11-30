module

public import PseudoExpSection4.Cor422

/-!
# Existence of standard contractions

By Corollary 3.5, every definable set has standard contractions (the remark after
Definition 4.18).

* `Hyp4X.step_fiber`: for `Y ⊆ VF × KΔ^m` definable over a base `S'` (applied to the fiber of
  `A ⊆ VF^{n₀+1} × KΔ^m` over `a ∈ VF^{n₀}`, with `S' = 𝕊⟨a⟩`), Corollary 3.5 gives a special
  bijection onto an `RV`-pullback; appending its output to the point (the `VF`-coordinate replaced
  by the new one) is a step on the fiber.
* `Hyp4X.exists_step`: these steps are described by `S`-definable families in `a` and glued by
  compactness into a step on `A`.
* `Hyp4X.exists_contrVal`: every `S`-definable set with graded `KΔ`-coordinates has a standard
  contraction.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 PseudoExp.Section4
  Polynomial

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M} {S : Set M}

/-- **A step on one fiber.** For `Y ⊆ VF × KΔ^m` definable over a base `S'`, there is an
`S'`-definable injection `y ↦ (F y 0, y_1, …, y_m, F y (m+1), …)` (the appended coordinates in
`KΔ`) whose image is an `RV`-pullback. -/
theorem Hyp4X.step_fiber {S' : Set M} (H : D.Hyp4X S') {m : ℕ} {Y : Set (Fin (m + 1) → M)}
    (hY : D.TKDef S' Y) (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) :
    ∃ (r : ℕ) (g : (Fin (m + 1) → M) → M) (h : (Fin (m + 1) → M) → (Fin r → M)),
      D.TKFunV S' (fun y => stepF (g y) (h y) y) ∧
      Set.InjOn (fun y => stepF (g y) (h y) y) Y ∧ (∀ y ∈ Y, ∀ t, h y t ∈ D.KΔ) ∧
      D.IsRVPullback ((fun y => stepF (g y) (h y) y) '' Y) := by
  classical
  have hS := H.closed
  obtain ⟨ℓ, Tc, -, hTv, hTpb⟩ := cor_3_5 H.yin H.tconvex H.res H.val hS H.gamma H.sat H.card hY
  set o : Fin (m + 1 + ℓ) := Fin.castAdd ℓ 0
  set c : (Fin (m + 1) → M) → Fin (m + 1 + ℓ) → M := fun y => D.chainFun Tc (padPt ℓ y)
  have hc : D.TKFunV S' c := tkFunV_chain_pad hTv
  have hcinj : Set.InjOn c Y := chain_pad_injOn hTv
  have hYo : D.OneVFAt Y 0 := fun y hy j hj => by
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.mpr hj
    exact (D.lg_of_mem_KΔ (hYK y hy l)).symm
  have hCo : D.OneVFAt (D.chainFun Tc '' padTo ℓ Y) o :=
    GeoValid.oneVFAt_image hTv.geoValid (by simp [o]) (oneVFAt_padTo hYo ℓ)
  have hcmem : ∀ y ∈ Y, c y ∈ D.chainFun Tc '' padTo ℓ Y := fun y hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  let g : (Fin (m + 1) → M) → M := fun y => c y o
  let h : (Fin (m + 1) → M) → (Fin (m + 1 + ℓ) → M) := fun y t => if t = o then 0 else c y t
  refine ⟨m + 1 + ℓ, g, h, ?_, ?_, ?_, ?_⟩
  · -- definability
    refine tkFunV_of_coords fun q => ?_
    refine Fin.addCases (fun j => ?_) (fun t => ?_) q
    · simp only [stepF, Fin.append_left]
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [Fin.cons_zero]; exact hc.coord o
      · simp only [Fin.cons_succ, Fin.tail]; exact tkFun1_var _
    · simp only [stepF, Fin.append_right]
      by_cases ht : t = o
      · simp only [h, ht, if_true]; exact tkFun1_zero'
      · simp only [h, ht, if_false]; exact hc.coord t
  · -- injectivity
    intro y hy y' hy' e
    have hcc : c y = c y' := by
      funext t
      by_cases ht : t = o
      · subst ht
        have := congrFun e (Fin.castAdd (m + 1 + ℓ) 0)
        simpa [stepF, g] using this
      · have := congrFun e (Fin.natAdd (m + 1) t)
        simpa [stepF, h, ht] using this
    exact hcinj hy hy' hcc
  · -- the appended coordinates lie in `KΔ`
    intro y hy t
    by_cases ht : t = o
    · simp only [h, ht, if_true]; exact D.lg_zero ▸ D.lg_mem_KΔ 0
    · simp only [h, ht, if_false]
      rw [hCo _ (hcmem y hy) t ht]; exact D.lg_mem_KΔ _
  · -- the image is an `RV`-pullback
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨F₀, hF₀⟩ := hTpb (c y) (hcmem y hy)
    refine ⟨(fun j : Fin (m + 1) => Fin.castAdd (m + 1 + ℓ) j) '' (Set.range Fin.succ) ∪
      (if o ∈ F₀ then {Fin.castAdd (m + 1 + ℓ) 0} else ∅) ∪
      (Fin.natAdd (m + 1)) '' (F₀ ∪ {o}), ?_⟩
    ext q
    constructor
    · rintro ⟨⟨y', hy', rfl⟩, hl⟩
      refine ⟨hl, fun j hj => ?_⟩
      have hl1 : D.lgv (c y') = D.lgv (c y) := by
        funext t
        by_cases ht : t = o
        · subst ht
          have := congrFun hl (Fin.castAdd (m + 1 + ℓ) 0)
          simpa [stepF, g, lgv] using this
        · have := congrFun hl (Fin.natAdd (m + 1) t)
          simpa [stepF, h, ht, lgv] using this
      have hmem : c y' ∈ D.lgFiber (D.chainFun Tc '' padTo ℓ Y) (D.lgv (c y)) :=
        ⟨hcmem y' hy', hl1⟩
      rw [hF₀] at hmem
      rcases hj with (⟨_, ⟨l, rfl⟩, rfl⟩ | hj) | ⟨t, ht, rfl⟩
      · simp only [stepF, Fin.append_left, Fin.cons_succ, Fin.tail, lgv]
        have := congrFun hl (Fin.castAdd (m + 1 + ℓ) l.succ)
        simp only [stepF, Fin.append_left, Fin.cons_succ, Fin.tail, lgv] at this
        rw [← this]; exact (D.lg_of_mem_KΔ (hYK y' hy' l)).symm
      · split_ifs at hj with ho
        · rw [Set.mem_singleton_iff] at hj; subst hj
          simp only [stepF, Fin.append_left, Fin.cons_zero, g, lgv]
          rw [hmem.2 o ho]; simp [stepF, g, lgv]
        · exact absurd hj (Set.notMem_empty _)
      · rcases ht with ht | ht
        · by_cases hto : t = o
          · subst hto; simp [stepF, h, lgv, D.lg_zero]
          · simp only [stepF, Fin.append_right, h, hto, if_false, lgv]
            rw [hmem.2 t ht]; simp [stepF, h, hto, lgv]
        · rw [Set.mem_singleton_iff] at ht; subst ht
          simp [stepF, h, lgv, D.lg_zero]
    · rintro ⟨hl, hfr⟩
      -- the point of the image of the chain with the same coordinates
      let c'' : Fin (m + 1 + ℓ) → M := fun t =>
        if t = o then q (Fin.castAdd (m + 1 + ℓ) 0) else q (Fin.natAdd (m + 1) t)
      have hc'' : c'' ∈ D.rvPolydisc (D.lgv (c y)) F₀ := by
        refine ⟨funext fun t => ?_, fun t ht => ?_⟩
        · by_cases hto : t = o
          · subst hto
            have := congrFun hl (Fin.castAdd (m + 1 + ℓ) 0)
            simpa [c'', stepF, g, lgv] using this
          · have := congrFun hl (Fin.natAdd (m + 1) t)
            simpa [c'', stepF, h, hto, lgv] using this
        · by_cases hto : t = o
          · subst hto
            have := hfr (Fin.castAdd (m + 1 + ℓ) 0) (Or.inl (Or.inr (by simp [ht])))
            simpa [c'', stepF, g, lgv] using this
          · have := hfr (Fin.natAdd (m + 1) t) (Or.inr ⟨t, Or.inl ht, rfl⟩)
            simpa [c'', stepF, h, hto, lgv] using this
      rw [← hF₀] at hc''
      obtain ⟨⟨_, ⟨y'', hy'', rfl⟩, he⟩, hl''⟩ := hc''
      have hly : D.lgv y'' = D.lgv y := by
        have := hTv.geoValid.lgv_eq_of_lgv_eq ⟨y'', hy'', rfl⟩ ⟨y, hy, rfl⟩ (he.symm ▸ hl'')
        funext j; have := congrFun this (Fin.castAdd ℓ j); simpa [lgv, padPt] using this
      have htail : Fin.tail y'' = Fin.tail y := by
        funext l
        have := congrFun hly l.succ
        simp only [lgv] at this
        rwa [D.lg_of_mem_KΔ (hYK y'' hy'' l), D.lg_of_mem_KΔ (hYK y hy l)] at this
      refine ⟨⟨y'', hy'', ?_⟩, hl⟩
      funext q'
      refine Fin.addCases (fun j => ?_) (fun t => ?_) q'
      · refine Fin.cases ?_ (fun l => ?_) j
        · have := congrFun he o
          simp only [stepF, Fin.append_left, Fin.cons_zero, g]
          rw [show c y'' = c'' from he]
          simp [c'']
        · simp only [stepF, Fin.append_left, Fin.cons_succ]
          rw [htail]
          have := hfr (Fin.castAdd (m + 1 + ℓ) l.succ) (Or.inl (Or.inl ⟨_, ⟨l, rfl⟩, rfl⟩))
          simp only [stepF, Fin.append_left, Fin.cons_succ, Fin.tail, lgv] at this
          rw [this, D.lg_of_mem_KΔ (hYK y hy l)]; rfl
      · simp only [stepF, Fin.append_right]
        by_cases hto : t = o
        · subst hto
          have := hfr (Fin.natAdd (m + 1) o) (Or.inr ⟨o, Or.inr rfl, rfl⟩)
          simp only [stepF, Fin.append_right, h, if_true, lgv, D.lg_zero] at this
          simp only [h, if_true]; exact this.symm
        · simp only [h, hto, if_false]
          rw [show c y'' = c'' from he]
          simp [c'', hto]

section Glue

variable {n₀ m : ℕ} (A : Set (Fin (n₀ + 1 + m) → M))

/-- A good description of a step on the fiber over `a`: the graph `Γ` of an injection of the
fiber of the form `y ↦ (z_0, y_1, …, y_m, z')` with `z'` in `KΔ`, whose image is an
`RV`-pullback. -/
def GoodStep (D : TKVFModel hT hexp M) (a : Fin n₀ → M) {r : ℕ}
    (Γ : Set (Fin (m + 1 + (m + 1 + r)) → M)) : Prop :=
  (∀ y, y ∈ fib1 A a → ∃ z, Fin.append y z ∈ Γ) ∧
  (∀ y z, Fin.append y z ∈ Γ → y ∈ fib1 A a) ∧
  (∀ y z z', Fin.append y z ∈ Γ → Fin.append y z' ∈ Γ → z = z') ∧
  (∀ y y' z, Fin.append y z ∈ Γ → Fin.append y' z ∈ Γ → y = y') ∧
  (∀ y z, Fin.append y z ∈ Γ → (∀ l : Fin m, z (Fin.castAdd r l.succ) = y l.succ) ∧
    ∀ t : Fin r, z (Fin.natAdd (m + 1) t) = D.lg (z (Fin.natAdd (m + 1) t))) ∧
  (∀ w, w ∈ D.rvHull {z | ∃ y, Fin.append y z ∈ Γ} → ∃ y, Fin.append y w ∈ Γ)

def goodStepSet (D : TKVFModel hT hexp M) (r : ℕ)
    (Zf : Set (Fin n₀ ⊕ Fin (m + 1 + (m + 1 + r)) → M)) : Set (Fin n₀ → M) :=
  {a | GoodStep A D a (fib Zf a)}

end Glue

theorem tkDef_goodStepSet {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)} (hA : D.TKDef S A)
    (r : ℕ) {Zf : Set (Fin n₀ ⊕ Fin (m + 1 + (m + 1 + r)) → M)} (hZf : D.TKDef S Zf) :
    D.TKDef S (goodStepSet A D r Zf) := by
  classical
  -- membership of `(a, y, z)` in the family, and of `(a, y)` in the fiber
  have hmemZ : ∀ {β : Type} [Finite β] (Ga : Fin n₀ → β) (Gy : Fin (m + 1) → β)
      (Gz : Fin (m + 1 + r) → β), D.TKDef S {w : β → M |
        Sum.elim (w ∘ Ga) (Fin.append (w ∘ Gy) (w ∘ Gz)) ∈ Zf} := by
    intro β _ Ga Gy Gz
    refine (tkDef_comp_mem hZf (Sum.elim Ga (Fin.append Gy Gz))).congr ?_
    ext w
    simp only [Set.mem_ofPred_eq]
    have : w ∘ Sum.elim Ga (Fin.append Gy Gz) = Sum.elim (w ∘ Ga) (Fin.append (w ∘ Gy) (w ∘ Gz)) := by
      funext q
      rcases q with q | q
      · rfl
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp
    rw [this]
  have hmemA : ∀ {β : Type} [Finite β] (Ga : Fin n₀ → β) (Gy : Fin (m + 1) → β),
      D.TKDef S {w : β → M | (w ∘ Gy) ∈ fib1 A (w ∘ Ga)} := by
    intro β _ Ga Gy
    refine (tkDef_comp_mem hA (Fin.append (Fin.lastCases (Gy 0) (fun i => Ga i))
      (fun l => Gy l.succ))).congr ?_
    ext w
    simp only [Set.mem_ofPred_eq, fib1]
    have : w ∘ Fin.append (Fin.lastCases (Gy 0) (fun i => Ga i)) (fun l => Gy l.succ) =
        Fin.append (Fin.snoc (w ∘ Ga) ((w ∘ Gy) 0)) (Fin.tail (w ∘ Gy)) := by
      funext q
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · simp only [Function.comp_apply, Fin.append_left]
        induction i using Fin.lastCases with
        | last => simp
        | cast i => simp
      · simp [Fin.tail]
    rw [this]
  -- the six conditions
  let Pa : Fin n₀ → Fin n₀ ⊕ ((Fin (m + 1) ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1 + r)) := Sum.inl
  have c1 : D.TKDef S {a : Fin n₀ → M | ∀ y : Fin (m + 1) → M, y ∈ fib1 A a →
      ∃ z : Fin (m + 1 + r) → M, Sum.elim a (Fin.append y z) ∈ Zf} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M) (y : Fin (m + 1) → M) => y ∈ fib1 A a →
      ∃ z : Fin (m + 1 + r) → M, Sum.elim a (Fin.append y z) ∈ Zf) ?_
    refine (hmemA Sum.inl Sum.inr).imp ?_ |>.congr rfl
    refine tkDef_exists (R := fun (w : Fin n₀ ⊕ Fin (m + 1) → M) (z : Fin (m + 1 + r) → M) =>
      Sum.elim (w ∘ Sum.inl) (Fin.append (w ∘ Sum.inr) z) ∈ Zf) ?_
    exact (hmemZ (fun i => Sum.inl (Sum.inl i)) (fun j => Sum.inl (Sum.inr j)) Sum.inr).congr rfl
  have c2 : D.TKDef S {a : Fin n₀ → M | ∀ w : Fin (m + 1) ⊕ Fin (m + 1 + r) → M,
      Sum.elim a (Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf → (w ∘ Sum.inl) ∈ fib1 A a} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M) (w : Fin (m + 1) ⊕ Fin (m + 1 + r) → M) =>
      Sum.elim a (Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf → (w ∘ Sum.inl) ∈ fib1 A a) ?_
    exact ((hmemZ Sum.inl (fun j => Sum.inr (Sum.inl j)) (fun j => Sum.inr (Sum.inr j))).imp
      (hmemA Sum.inl (fun j => Sum.inr (Sum.inl j)))).congr rfl
  have c3 : D.TKDef S {a : Fin n₀ → M |
      ∀ w : (Fin (m + 1) ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1 + r) → M,
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr)) ∈ Zf →
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      w ∘ Sum.inl ∘ Sum.inr = w ∘ Sum.inr} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M)
      (w : (Fin (m + 1) ⊕ Fin (m + 1 + r)) ⊕ Fin (m + 1 + r) → M) =>
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr)) ∈ Zf →
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      w ∘ Sum.inl ∘ Sum.inr = w ∘ Sum.inr) ?_
    exact ((hmemZ Pa (fun j => Sum.inr (Sum.inl (Sum.inl j)))
      (fun j => Sum.inr (Sum.inl (Sum.inr j)))).imp
      ((hmemZ Pa (fun j => Sum.inr (Sum.inl (Sum.inl j))) (fun j => Sum.inr (Sum.inr j))).imp
        (tkDef_eqV (tkFunV_comp_map (fun j => Sum.inr (Sum.inl (Sum.inr j))))
          (tkFunV_comp_map (fun j => Sum.inr (Sum.inr j)))))).congr rfl
  have c4 : D.TKDef S {a : Fin n₀ → M |
      ∀ w : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1 + r) → M,
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr)) ∈ Zf →
      w ∘ Sum.inl ∘ Sum.inl = w ∘ Sum.inl ∘ Sum.inr} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M)
      (w : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ Fin (m + 1 + r) → M) =>
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      Sum.elim a (Fin.append (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr)) ∈ Zf →
      w ∘ Sum.inl ∘ Sum.inl = w ∘ Sum.inl ∘ Sum.inr) ?_
    exact ((hmemZ Sum.inl (fun j => Sum.inr (Sum.inl (Sum.inl j)))
      (fun j => Sum.inr (Sum.inr j))).imp
      ((hmemZ Sum.inl (fun j => Sum.inr (Sum.inl (Sum.inr j))) (fun j => Sum.inr (Sum.inr j))).imp
        (tkDef_eqV (tkFunV_comp_map (fun j => Sum.inr (Sum.inl (Sum.inl j))))
          (tkFunV_comp_map (fun j => Sum.inr (Sum.inl (Sum.inr j))))))).congr rfl
  have c5 : D.TKDef S {a : Fin n₀ → M | ∀ w : Fin (m + 1) ⊕ Fin (m + 1 + r) → M,
      Sum.elim a (Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      (∀ l : Fin m, w (Sum.inr (Fin.castAdd r l.succ)) = w (Sum.inl l.succ)) ∧
      ∀ t : Fin r, w (Sum.inr (Fin.natAdd (m + 1) t)) = D.lg (w (Sum.inr (Fin.natAdd (m + 1) t)))} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M) (w : Fin (m + 1) ⊕ Fin (m + 1 + r) → M) =>
      Sum.elim a (Fin.append (w ∘ Sum.inl) (w ∘ Sum.inr)) ∈ Zf →
      (∀ l : Fin m, w (Sum.inr (Fin.castAdd r l.succ)) = w (Sum.inl l.succ)) ∧
      ∀ t : Fin r, w (Sum.inr (Fin.natAdd (m + 1) t)) =
        D.lg (w (Sum.inr (Fin.natAdd (m + 1) t)))) ?_
    refine ((hmemZ Sum.inl (fun j => Sum.inr (Sum.inl j)) (fun j => Sum.inr (Sum.inr j))).imp
      ((tkDef_iInter fun l : Fin m => tkDef_eq
        (tkFun1_var (Sum.inr (Sum.inr (Fin.castAdd r l.succ)) :
          Fin n₀ ⊕ (Fin (m + 1) ⊕ Fin (m + 1 + r))))
        (tkFun1_var (Sum.inr (Sum.inl l.succ) : Fin n₀ ⊕ (Fin (m + 1) ⊕ Fin (m + 1 + r))))).inter
      (tkDef_iInter fun t : Fin r => tkDef_eq
        (tkFun1_var (Sum.inr (Sum.inr (Fin.natAdd (m + 1) t)) :
          Fin n₀ ⊕ (Fin (m + 1) ⊕ Fin (m + 1 + r))))
        (tkFun1_var (Sum.inr (Sum.inr (Fin.natAdd (m + 1) t)) :
          Fin n₀ ⊕ (Fin (m + 1) ⊕ Fin (m + 1 + r)))).lg))).congr ?_
    ext w; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  -- the image family and its hulls
  let ImF : Set (Fin n₀ ⊕ Fin (m + 1 + r) → M) :=
    {u | ∃ y : Fin (m + 1) → M, Sum.elim (u ∘ Sum.inl) (Fin.append y (u ∘ Sum.inr)) ∈ Zf}
  have hImF : D.TKDef S ImF := by
    refine tkDef_exists (R := fun (u : Fin n₀ ⊕ Fin (m + 1 + r) → M) (y : Fin (m + 1) → M) =>
      Sum.elim (u ∘ Sum.inl) (Fin.append y (u ∘ Sum.inr)) ∈ Zf) ?_
    exact (hmemZ (fun i => Sum.inl (Sum.inl i)) Sum.inr (fun j => Sum.inl (Sum.inr j))).congr rfl
  have c6 : D.TKDef S {a : Fin n₀ → M | ∀ w : Fin (m + 1 + r) → M,
      w ∈ D.rvHull (fib ImF a) → w ∈ fib ImF a} := by
    refine tkDef_forall (R := fun (a : Fin n₀ → M) (w : Fin (m + 1 + r) → M) =>
      w ∈ D.rvHull (fib ImF a) → w ∈ fib ImF a) ?_
    exact (tkDef_fib_rvHull hImF (tkFunV_comp_map Sum.inl) (tkFunV_comp_map Sum.inr)).imp
      (tkDef_mem_fib hImF (tkFunV_comp_map Sum.inl) (tkFunV_comp_map Sum.inr))
  refine (c1.inter (c2.inter (c3.inter (c4.inter (c5.inter c6))))).congr ?_
  ext a
  have hImfib : fib ImF a = {z | ∃ y, Fin.append y z ∈ fib Zf a} := by
    ext z; simp only [fib, ImF, Set.mem_ofPred_eq]; rfl
  simp only [goodStepSet, GoodStep, Set.mem_inter_iff, Set.mem_ofPred_eq, hImfib]
  simp only [fib, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨g1, fun y z h => g2 (Sum.elim y z) h, fun y z z' h h' => ?_,
      fun y y' z h h' => ?_, fun y z h => ?_, fun w hw => ?_⟩
    · exact g3 (Sum.elim (Sum.elim y z) z') h h'
    · exact g4 (Sum.elim (Sum.elim y y') z) h h'
    · exact g5 (Sum.elim y z) h
    · exact g6 w hw
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨g1, fun w h => g2 _ _ h, fun w h h' => g3 _ _ _ h h', fun w h h' => g4 _ _ _ h h',
      fun w h => g5 _ _ h, fun w hw => g6 w hw⟩

/-- **Existence of a step**, glued from the steps on the fibers by compactness. -/
theorem Hyp4X.exists_step (H : D.Hyp4X S) {n₀ m : ℕ} {A : Set (Fin (n₀ + 1 + m) → M)}
    (hA : D.TKDef S A) (hK : D.KTail A) :
    ∃ (r : ℕ) (g : (Fin n₀ → M) → (Fin (m + 1) → M) → M)
      (h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin r → M)), D.IsStep S A g h := by
  classical
  have hS := H.closed
  -- the steps on the fibers, as families
  have hex : ∀ a ∈ (Set.univ : Set (Fin n₀ → M)), ∃ r,
      ∃ Zf : Set (Fin n₀ ⊕ Fin (m + 1 + (m + 1 + r)) → M), D.TKDef S Zf ∧
        a ∈ goodStepSet A D r Zf := by
    intro a _
    let H' := H.change (S := S) (A := Set.range a) (Set.finite_range a)
    obtain ⟨r, g₀, h₀, hst, hinj, hhK, hpb⟩ := H'.step_fiber (tkDef_fib1 hA a) (fib1_KΔ hK a)
    let Γ : Set (Fin (m + 1 + (m + 1 + r)) → M) :=
      {x | (fun j => x (Fin.castAdd _ j)) ∈ fib1 A a ∧
        (fun j => x (Fin.natAdd (m + 1) j)) =
          stepF (g₀ fun j => x (Fin.castAdd _ j)) (h₀ fun j => x (Fin.castAdd _ j))
            fun j => x (Fin.castAdd _ j)}
    have hΓ : D.TKDef (tkClosure D (S ∪ Set.range a)) Γ :=
      ((tkFunV_comp_map (Fin.castAdd (m + 1 + r))).preimage (tkDef_fib1 hA a)).inter
        (tkDef_eqV (tkFunV_comp_map (Fin.natAdd (m + 1)))
          ((tkFunV_comp_map (Fin.castAdd (m + 1 + r))).comp hst))
    obtain ⟨Zf, hZf, hfib⟩ := exists_family a hΓ
    refine ⟨r, Zf, hZf, ?_⟩
    show GoodStep A D a (fib Zf a)
    rw [hfib]
    have hmem : ∀ y z, Fin.append y z ∈ Γ ↔ y ∈ fib1 A a ∧ z = stepF (g₀ y) (h₀ y) y := by
      intro y z; simp [Γ]
    refine ⟨fun y hy => ⟨_, (hmem _ _).mpr ⟨hy, rfl⟩⟩, fun y z hz => ((hmem _ _).mp hz).1,
      fun y z z' hz hz' => ?_, fun y y' z hz hz' => ?_, fun y z hz => ?_, fun w hw => ?_⟩
    · rw [((hmem _ _).mp hz).2, ((hmem _ _).mp hz').2]
    · obtain ⟨hy, rfl⟩ := (hmem _ _).mp hz
      obtain ⟨hy', e⟩ := (hmem _ _).mp hz'
      exact hinj hy hy' e
    · obtain ⟨hy, rfl⟩ := (hmem _ _).mp hz
      refine ⟨fun l => by simp [stepF, Fin.tail], fun t => ?_⟩
      simp only [stepF, Fin.append_right]
      exact (D.lg_of_mem_KΔ (hhK y hy t)).symm
    · have himg : {z | ∃ y, Fin.append y z ∈ Γ} = (fun y => stepF (g₀ y) (h₀ y) y) '' fib1 A a := by
        ext z
        constructor
        · rintro ⟨y, hz⟩; obtain ⟨hy, rfl⟩ := (hmem _ _).mp hz; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hmem _ _).mpr ⟨hy, rfl⟩⟩
      rw [himg, rvHull_eq_self_iff.mpr hpb] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨y, (hmem _ _).mpr ⟨hy, rfl⟩⟩
  obtain ⟨p, rs, Zfs, hZfs, hcov⟩ := H.exists_finite_cover' (tkDef_univ (α := Fin n₀))
    (fun r => m + 1 + (m + 1 + r)) (fun r Zf => goodStepSet A D r Zf)
    (fun r Zf hZf => tkDef_goodStepSet hA r hZf) hex
  set W' : Fin p → Set (Fin n₀ → M) := fun j => goodStepSet A D (rs j) (Zfs j)
  have hW' : ∀ j, D.TKDef S (W' j) := fun j => tkDef_goodStepSet hA (rs j) (hZfs j)
  obtain ⟨j₀, -⟩ := hcov (fun _ => 0) (Set.mem_univ _)
  let jOf : (Fin n₀ → M) → Fin p := fun a =>
    if h : ∃ j, a ∈ firstPiece W' j then Classical.choose h else j₀
  have hjOf : ∀ a, a ∈ firstPiece W' (jOf a) := by
    intro a
    have h : ∃ j, a ∈ firstPiece W' j := exists_firstPiece (hcov a (Set.mem_univ _))
    simp only [jOf, dif_pos h]
    exact Classical.choose_spec h
  have hgood : ∀ a, GoodStep A D a (fib (Zfs (jOf a)) a) := fun a =>
    (firstPiece_subset W' _ (hjOf a) : _)
  let zOf : (a : Fin n₀ → M) → (Fin (m + 1) → M) → Fin (m + 1 + rs (jOf a)) → M := fun a y =>
    if h : ∃ z, Fin.append y z ∈ fib (Zfs (jOf a)) a then Classical.choose h else 0
  have hz : ∀ a y, y ∈ fib1 A a → Fin.append y (zOf a y) ∈ fib (Zfs (jOf a)) a := by
    intro a y hy
    have h := (hgood a).1 y hy
    simp only [zOf, dif_pos h]
    exact Classical.choose_spec h
  set R := Finset.univ.sup rs
  have hrR : ∀ j, rs j ≤ R := fun j => Finset.le_sup (Finset.mem_univ j)
  let g : (Fin n₀ → M) → (Fin (m + 1) → M) → M := fun a y => zOf a y (Fin.castAdd _ 0)
  let h : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin R → M) := fun a y t =>
    if ht : t.val < rs (jOf a) then zOf a y (Fin.natAdd (m + 1) ⟨t.val, ht⟩) else 0
  -- the step map is the padded description
  let padR : (a : Fin n₀ → M) → (Fin (m + 1 + rs (jOf a)) → M) → Fin (m + 1 + R) → M :=
    fun a z q => if hq : q.val < m + 1 + rs (jOf a) then z ⟨q.val, hq⟩ else 0
  have hstepEq : ∀ a y, y ∈ fib1 A a → stepMap g h a y = padR a (zOf a y) := by
    intro a y hy
    have htail := ((hgood a).2.2.2.2.1 y (zOf a y) (hz a y hy)).1
    funext q
    refine Fin.addCases (fun j => ?_) (fun t => ?_) q
    · simp only [stepMap, stepF, Fin.append_left, padR, Fin.coe_castAdd,
        dif_pos (show j.val < m + 1 + rs (jOf a) by omega)]
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [Fin.cons_zero, g]; rfl
      · simp only [Fin.cons_succ, Fin.tail]
        rw [← htail l]; rfl
    · simp only [stepMap, stepF, Fin.append_right, padR, Fin.coe_natAdd, h]
      by_cases ht : t.val < rs (jOf a)
      · rw [dif_pos ht, dif_pos (by omega)]; rfl
      · rw [dif_neg ht, dif_neg (by omega)]
  refine ⟨R, g, h, ⟨?_, ?_, ?_, ?_⟩⟩
  · -- definability, through the graph
    have hpieces : ∀ j : Fin p, D.TKDef S {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
        (fun i => u (Sum.inl (Fin.castAdd _ i))) ∈ firstPiece W' j ∧
        ((∃ z : Fin (m + 1 + rs j) → M,
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i))) ∧
          u ∘ Sum.inr = stepF (z (Fin.castAdd _ 0))
            (fun t : Fin R => if ht : t.val < rs j then z (Fin.natAdd (m + 1) ⟨t.val, ht⟩) else 0)
            (fun l => u (Sum.inl (Fin.natAdd n₀ l)))) ∨
        ((¬ ∃ z : Fin (m + 1 + rs j) → M,
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i)))) ∧
          u ∘ Sum.inr = stepF 0 (fun _ : Fin R => 0) (fun l => u (Sum.inl (Fin.natAdd n₀ l)))))} := by
      intro j
      have hmz : D.TKDef S {w : (Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R)) ⊕ Fin (m + 1 + rs j) → M |
          Fin.append (fun l => w (Sum.inl (Sum.inl (Fin.natAdd n₀ l)))) (w ∘ Sum.inr) ∈
            fib (Zfs j) (fun i => w (Sum.inl (Sum.inl (Fin.castAdd _ i))))} := by
        refine (tkDef_comp_mem (hZfs j) (Sum.elim (fun i => Sum.inl (Sum.inl (Fin.castAdd _ i)))
          (Fin.append (fun l => Sum.inl (Sum.inl (Fin.natAdd n₀ l))) Sum.inr))).congr ?_
        ext w
        simp only [Set.mem_ofPred_eq, fib]
        have : w ∘ Sum.elim (fun i => Sum.inl (Sum.inl (Fin.castAdd _ i)))
            (Fin.append (fun l => Sum.inl (Sum.inl (Fin.natAdd n₀ l))) Sum.inr) =
            Sum.elim (fun i => w (Sum.inl (Sum.inl (Fin.castAdd _ i))))
              (Fin.append (fun l => w (Sum.inl (Sum.inl (Fin.natAdd n₀ l)))) (w ∘ Sum.inr)) := by
          funext q
          rcases q with q | q
          · rfl
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) q <;> simp
        rw [this]
      have hrhs : D.TKFunV S fun w : (Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R)) ⊕ Fin (m + 1 + rs j) → M =>
          stepF (w (Sum.inr (Fin.castAdd _ 0)))
            (fun t : Fin R => if ht : t.val < rs j then w (Sum.inr (Fin.natAdd (m + 1) ⟨t.val, ht⟩))
              else 0) (fun l => w (Sum.inl (Sum.inl (Fin.natAdd n₀ l)))) := by
        refine tkFunV_of_coords fun q => ?_
        refine Fin.addCases (fun i => ?_) (fun t => ?_) q
        · simp only [stepF, Fin.append_left]
          refine Fin.cases ?_ (fun l => ?_) i
          · simp only [Fin.cons_zero]; exact tkFun1_var _
          · simp only [Fin.cons_succ, Fin.tail]; exact tkFun1_var _
        · simp only [stepF, Fin.append_right]
          by_cases ht : t.val < rs j
          · simp only [ht, dite_true]; exact tkFun1_var _
          · simp only [ht, dite_false]; exact tkFun1_zero'
      have hrhs0 : D.TKFunV S fun u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M =>
          stepF 0 (fun _ : Fin R => 0) (fun l => u (Sum.inl (Fin.natAdd n₀ l))) := by
        refine tkFunV_of_coords fun q => ?_
        refine Fin.addCases (fun i => ?_) (fun t => ?_) q
        · simp only [stepF, Fin.append_left]
          refine Fin.cases ?_ (fun l => ?_) i
          · simp only [Fin.cons_zero]; exact tkFun1_zero'
          · simp only [Fin.cons_succ, Fin.tail]; exact tkFun1_var _
        · simp only [stepF, Fin.append_right]; exact tkFun1_zero'
      have hex1 : D.TKDef S {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
          ∃ z : Fin (m + 1 + rs j) → M,
            Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
              fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i))) ∧
            u ∘ Sum.inr = stepF (z (Fin.castAdd _ 0))
              (fun t : Fin R => if ht : t.val < rs j then z (Fin.natAdd (m + 1) ⟨t.val, ht⟩) else 0)
              (fun l => u (Sum.inl (Fin.natAdd n₀ l)))} := by
        refine tkDef_exists (R := fun (u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M)
          (z : Fin (m + 1 + rs j) → M) =>
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i))) ∧
          u ∘ Sum.inr = stepF (z (Fin.castAdd _ 0))
            (fun t : Fin R => if ht : t.val < rs j then z (Fin.natAdd (m + 1) ⟨t.val, ht⟩) else 0)
            (fun l => u (Sum.inl (Fin.natAdd n₀ l)))) ?_
        exact (hmz.inter (tkDef_eqV (tkFunV_comp_map (fun q => Sum.inl (Sum.inr q))) hrhs)).congr rfl
      have hex0 : D.TKDef S {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
          ∃ z : Fin (m + 1 + rs j) → M,
            Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
              fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i)))} := by
        refine tkDef_exists (R := fun (u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M)
          (z : Fin (m + 1 + rs j) → M) =>
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i)))) ?_
        exact hmz.congr rfl
      have hwp : D.TKFunV S fun u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M =>
          (fun i => u (Sum.inl (Fin.castAdd _ i)) : Fin n₀ → M) := tkFunV_comp_map _
      exact (hwp.preimage (tkDef_firstPiece hW' j)).inter
        (hex1.union (hex0.compl.inter (tkDef_eqV (tkFunV_comp_map Sum.inr) hrhs0)))
    have e : {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
        u ∘ Sum.inr = stepMap g h (fun j => (u ∘ Sum.inl) (Fin.castAdd (m + 1) j))
          (fun l => (u ∘ Sum.inl) (Fin.natAdd n₀ l))} =
        ⋃ j : Fin p, {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
        (fun i => u (Sum.inl (Fin.castAdd _ i))) ∈ firstPiece W' j ∧
        ((∃ z : Fin (m + 1 + rs j) → M,
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i))) ∧
          u ∘ Sum.inr = stepF (z (Fin.castAdd _ 0))
            (fun t : Fin R => if ht : t.val < rs j then z (Fin.natAdd (m + 1) ⟨t.val, ht⟩) else 0)
            (fun l => u (Sum.inl (Fin.natAdd n₀ l)))) ∨
        ((¬ ∃ z : Fin (m + 1 + rs j) → M,
          Fin.append (fun l => u (Sum.inl (Fin.natAdd n₀ l))) z ∈
            fib (Zfs j) (fun i => u (Sum.inl (Fin.castAdd _ i)))) ∧
          u ∘ Sum.inr = stepF 0 (fun _ : Fin R => 0) (fun l => u (Sum.inl (Fin.natAdd n₀ l)))))} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.comp_apply]
      set a := fun i => u (Sum.inl (Fin.castAdd (m + 1) i))
      set y := fun l => u (Sum.inl (Fin.natAdd n₀ l))
      constructor
      · intro hu
        refine ⟨jOf a, hjOf a, ?_⟩
        by_cases hzex : ∃ z, Fin.append y z ∈ fib (Zfs (jOf a)) a
        · left
          have hy : y ∈ fib1 A a := (hgood a).2.1 y _ (Classical.choose_spec hzex)
          refine ⟨zOf a y, hz a y hy, ?_⟩
          rw [hu]
          rfl
        · right
          refine ⟨hzex, ?_⟩
          rw [hu]
          simp only [stepMap, g, h, zOf, dif_neg hzex]
          congr 1
          funext t
          split_ifs <;> rfl
      · rintro ⟨j, hj, hu⟩
        have hjj : j = jOf a := firstPiece_disjoint hj (hjOf a)
        subst hjj
        rcases hu with ⟨z, hzm, hu⟩ | ⟨hzex, hu⟩
        · have hy : y ∈ fib1 A a := (hgood a).2.1 y z hzm
          have hzz : z = zOf a y := (hgood a).2.2.1 y z _ hzm (hz a y hy)
          rw [hu, hzz]
          rfl
        · rw [hu]
          simp only [stepMap, g, h, zOf, dif_neg hzex]
          congr 1
          funext t
          split_ifs <;> rfl
    show D.TKDef S _
    let _ := D.toLTKStructure
    show S.Definable (LTK L) {u : Fin (n₀ + (m + 1)) ⊕ Fin (m + 1 + R) → M |
      u ∘ Sum.inr = stepMap g h (fun j => (u ∘ Sum.inl) (Fin.castAdd (m + 1) j))
        (fun l => (u ∘ Sum.inl) (Fin.natAdd n₀ l))}
    rw [e]
    exact Set.definable_iUnion_of_finite (fun j => hpieces j)
  · -- injectivity on the fibers
    intro a y hy y' hy' e
    rw [hstepEq a y hy, hstepEq a y' hy'] at e
    have hzz : zOf a y = zOf a y' := by
      funext q
      have := congrFun e ⟨q.val, by have := hrR (jOf a); omega⟩
      simpa [padR, q.isLt] using this
    exact (hgood a).2.2.2.1 y y' _ (hz a y hy) (hzz ▸ hz a y' hy')
  · -- the appended coordinates lie in `KΔ`
    intro a y hy t
    simp only [h]
    split_ifs with ht
    · rw [((hgood a).2.2.2.2.1 y (zOf a y) (hz a y hy)).2 ⟨t.val, ht⟩]; exact D.lg_mem_KΔ _
    · exact D.lg_zero ▸ D.lg_mem_KΔ 0
  · -- the images of the fibers are `RV`-pullbacks
    intro a
    set Im := {z | ∃ y, Fin.append y z ∈ fib (Zfs (jOf a)) a}
    have hIm : D.IsRVPullback Im :=
      rvHull_eq_self_iff.mp (Set.Subset.antisymm (fun w hw => (hgood a).2.2.2.2.2 w hw)
        (subset_rvHull Im))
    have himg : stepMap g h a '' fib1 A a = padR a '' Im := by
      ext q
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨zOf a y, ⟨y, hz a y hy⟩, (hstepEq a y hy).symm⟩
      · rintro ⟨z, ⟨y, hyz⟩, rfl⟩
        have hy : y ∈ fib1 A a := (hgood a).2.1 y z hyz
        refine ⟨y, hy, ?_⟩
        rw [hstepEq a y hy, (hgood a).2.2.1 y z _ hyz (hz a y hy)]
    have hcard : m + 1 + R = m + 1 + rs (jOf a) + (R - rs (jOf a)) := by
      have := hrR (jOf a); omega
    have hpad : padR a '' Im = (fun w => w ∘ (finCongr hcard)) '' padTo (R - rs (jOf a)) Im := by
      rw [padTo, Set.image_image]
      refine Set.image_congr fun z _ => ?_
      funext q
      simp only [padR, padPt, Function.comp_apply, finCongr_apply]
      by_cases hq : q.val < m + 1 + rs (jOf a)
      · rw [dif_pos hq]
        have : Fin.cast hcard q = Fin.castAdd (R - rs (jOf a)) ⟨q.val, hq⟩ := Fin.ext rfl
        rw [this, Fin.append_left]
      · rw [dif_neg hq]
        have : Fin.cast hcard q = Fin.natAdd (m + 1 + rs (jOf a))
            ⟨q.val - (m + 1 + rs (jOf a)), by omega⟩ := Fin.ext (by simp; omega)
        rw [this, Fin.append_right]; rfl
    rw [himg, hpad]
    exact isRVPullback_relabel (finCongr hcard) (isRVPullback_padTo hIm _)

/-- **Every definable set with graded `KΔ`-coordinates has a standard contraction.** -/
theorem Hyp4X.exists_contrVal (H : D.Hyp4X S) : ∀ (n : ℕ) {m : ℕ} (Fl : Finset (Fin m))
    {A : Set (Fin (n + m) → M)}, D.TKDef S A → D.KTail A →
    ∃ c, ContrVal S H.vdd n m Fl A c
  | 0, m, Fl, A, _, _ => ⟨_, ContrVal.nil Fl A⟩
  | n₀ + 1, m, Fl, A, hA, hK => by
    obtain ⟨r, g, h, hstep⟩ := H.exists_step hA hK
    obtain ⟨c, hc⟩ := H.exists_contrVal n₀ (newFl Fl r) (tkDef_contr hA hstep)
      (kTail_contr A g h)
    exact ⟨c, ContrVal.cons hstep hc⟩

end TKVFModel

end PseudoExp.Section2
