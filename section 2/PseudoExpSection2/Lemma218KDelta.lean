module

public import PseudoExpSection2.Lemma218

/-!
# The observation after Lemma 2.18: the codomain `K ∪ Δ`

The paper observes that the codomain of `p` in Lemma 2.18 may be restricted to `K ∪ Δ` by
recording each entry `w` of `p` through a pair in `K × Δ`. The pair used here is
`ac(w)/vv(w) ∈ K`, `π(vv(w)) ∈ Δ`, whose product is `w` for `w ∈ KΔ`
(`lg w = w`). The fibers of `p` do not change, and the new fiber formula is
`∃ W (⋀ⱼ Wⱼ = kⱼ · dⱼ ∧ φ(X, W, c))`, an `L_TΓ`-formula (`lemma_2_18_KΔ`).
-/

public section

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

theorem FForm.IsTΓ.exV {nv ng : ℕ} {φ : FForm L (nv + 1) ng} (h : φ.IsTΓ) :
    (FForm.exV φ).IsTΓ :=
  (FForm.IsTΓ.allV h.neg).neg

theorem FForm.IsTΓ.exVs {nv ng : ℕ} : ∀ (k : ℕ) {φ : FForm L (nv + k) ng}, φ.IsTΓ →
    (FForm.exVs k φ).IsTΓ
  | 0, _, h => h
  | k + 1, _, h => FForm.IsTΓ.exVs k h.exV

theorem FForm.isTΓ_allOf {nv ng : ℕ} (l : List (FForm L nv ng)) (h : ∀ φ ∈ l, φ.IsTΓ) :
    (FForm.allOf l).IsTΓ := by
  induction l with
  | nil => exact FForm.isTΓ_verum
  | cons φ l ih =>
    exact (h φ List.mem_cons_self).conj (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

namespace TKVFModel

variable (D : TKVFModel hT hexp M)

/-- The `K`-coordinate `ac(w)/vv(w)` of `w ∈ KΔ`. -/
@[expose] def kco (w : M) : M := D.ac w / D.vv w

/-- The `Δ`-coordinate `π(vv(w))` of `w ∈ KΔ`. -/
@[expose] def dco (w : M) : M := D.π (D.vv w)

theorem kco_mem (w : M) : D.kco w ∈ D.K := by
  by_cases hw : w = 0
  · rw [kco, hw, D.ac_zero, zero_div]; exact D.K.zero_mem
  · exact D.K.div_mem (D.ac_mem w hw) (D.vv_mem w hw)

theorem kco_mul_dco {w : M} (hw : w ∈ D.KΔ) : D.kco w * D.dco w = w := by
  rw [kco, dco, mul_comm, ← SignedValuedData.lg]
  exact D.toSignedValuedData.lg_of_mem_KΔ hw

theorem realize_kcoT {V : Type*} (v : V → M) (a : (LTK L).Term V) :
    (letI := D.toLTKStructure; (mulT hT.terms (appT .ac a) (invT hT.terms (appT .vv a))).realize v) =
      D.kco (letI := D.toLTKStructure; a.realize v) := by
  letI := D.toLTKStructure
  simp only [realize_mulT D.interprets_terms, realize_invT D.interprets_terms, realize_appT]
  rw [kco, div_eq_mul_inv]
  rfl

theorem realize_dcoT {V : Type*} (v : V → M) (a : (LTK L).Term V) :
    (letI := D.toLTKStructure; (appT .π (appT .vv a)).realize v) =
      D.dco (letI := D.toLTKStructure; a.realize v) := by
  letI := D.toLTKStructure
  simp only [realize_appT]
  rfl

/-- **The observation after Lemma 2.18**, with each entry `w` of `p` recorded through
`ac(w)/vv(w) ∈ K` and `π(vv(w)) ∈ Δ`: the map `p` can take values in `K ∪ Δ`, with the other
properties of Lemma 2.18. Assumes the cited hypotheses of Theorem 2.13. -/
theorem lemma_2_18_KΔ {Tconvex : (convexLanguage L).Theory} (hTc : TConvexQE hT Tconvex)
    (hres : ResidualStep hT hexp) (hval : ValuationalStep hT hexp)
    {n q : ℕ} (ψ : (LTK L).Formula (Fin n ⊕ Fin q)) (c : Fin q → M) :
    ∃ (m : ℕ) (p : (Fin n → M) → Fin (m + m) → M) (φ : FForm L (n + (m + m) + q) 0),
      φ.IsTΓ ∧ (∀ x (j : Fin m), p x (Fin.castAdd m j) ∈ D.K ∧
        ∃ k ∈ D.K, p x (Fin.natAdd m j) = D.π k) ∧
      (letI := D.toLTKStructure; (Set.univ : Set M).Definable (LTK L)
        {z : Fin (n + (m + m)) → M |
          (fun j => z (Fin.natAdd n j)) = p (fun i => z (Fin.castAdd (m + m) i))}) ∧
      (∀ x x', p x' = p x → ((letI := D.toLTKStructure; ψ.Realize (Sum.elim x' c)) ↔
        (letI := D.toLTKStructure; ψ.Realize (Sum.elim x c)))) ∧
      ∀ x x', (letI := D.toLTKStructure;
        φ.Realize (Fin.append (Fin.append x' (p x)) c) Fin.elim0) ↔ p x' = p x := by
  classical
  letI := D.toLTKStructure
  obtain ⟨m, p₀, φ₀, hφ₀, hmem, hdef, huni, hfib⟩ := D.lemma_2_18 hTc hres hval ψ c
  let p : (Fin n → M) → Fin (m + m) → M := fun x =>
    Fin.append (fun j => D.kco (p₀ x j)) (fun j => D.dco (p₀ x j))
  have hpp : ∀ x x', p x' = p x ↔ p₀ x' = p₀ x := by
    intro x x'
    constructor
    · intro h
      funext j
      have h1 := congrFun h (Fin.castAdd m j)
      have h2 := congrFun h (Fin.natAdd m j)
      simp only [p, Fin.append_left, Fin.append_right] at h1 h2
      rw [← D.kco_mul_dco (hmem x' j), ← D.kco_mul_dco (hmem x j), h1, h2]
    · intro h
      simp only [p, h]
  -- the fiber formula
  let N := n + (m + m) + q + m
  let W : Fin m → Fin N := fun j => Fin.natAdd (n + (m + m) + q) j
  let Kp : Fin m → Fin N := fun j => Fin.castAdd m (posY n (m + m) q (Fin.castAdd m j))
  let Dp : Fin m → Fin N := fun j => Fin.castAdd m (posY n (m + m) q (Fin.natAdd m j))
  let r : Fin (n + m + q) → Fin N :=
    layout (Fin.castAdd m ∘ posX n (m + m) q) W (Fin.castAdd m ∘ posC n (m + m) q)
  let θ : FForm L N 0 := FForm.conj
    (FForm.allOf (List.ofFn fun j => .equal (.varV (W j)) (mulV hT.terms (.varV (Kp j)) (.varV (Dp j)))))
    (φ₀.rename r id)
  have hθ : θ.IsTΓ := (FForm.isTΓ_allOf _ (by
    intro χ hχ
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hχ
    exact .equalV (.varV _) (isTV_mulV _ (.varV _) (.varV _)))).conj (hφ₀.rename _ _)
  refine ⟨m, p, FForm.exVs m θ, hθ.exVs m, fun x j => ⟨?_, ?_⟩, ?_, fun x x' h => huni x x'
    ((hpp x x').mp h), fun x x' => ?_⟩
  · simp only [p, Fin.append_left]
    exact D.kco_mem _
  · simp only [p, Fin.append_right]
    refine ⟨_, ?_, rfl⟩
    by_cases h0 : p₀ x j = 0
    · rw [h0, D.vv_zero]; exact D.K.zero_mem
    · exact D.vv_mem _ h0
  · -- `p` is definable: the graph of `p₀`, composed with the coordinates
    let S : Set (Fin ((n + m) + (m + m)) → M) :=
      {v | (fun i => v (Fin.castAdd (m + m) i)) ∈
          {u : Fin (n + m) → M | (fun j => u (Fin.natAdd n j)) = p₀ (fun i => u (Fin.castAdd m i))}} ∩
        {v | (Formula.iInf fun j : Fin m =>
          (Term.var (Fin.natAdd (n + m) (Fin.castAdd m j))).equal
            (mulT hT.terms (appT .ac (Term.var (Fin.castAdd (m + m) (Fin.natAdd n j))))
              (invT hT.terms (appT .vv (Term.var (Fin.castAdd (m + m) (Fin.natAdd n j)))))) ⊓
          (Term.var (Fin.natAdd (n + m) (Fin.natAdd m j))).equal
            (appT .π (appT .vv (Term.var (Fin.castAdd (m + m) (Fin.natAdd n j)))))).Realize v}
    have hS : (Set.univ : Set M).Definable (LTK L) S :=
      (hdef.preimage_comp _).inter (definable_formula_noparams _)
    let f : Fin (n + (m + m)) → Fin ((n + m) + (m + m)) :=
      Fin.append (fun i => Fin.castAdd (m + m) (Fin.castAdd m i)) (Fin.natAdd (n + m))
    convert hS.image_comp f using 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, S, Set.mem_inter_iff, Formula.realize_iInf,
      Formula.realize_inf, Formula.realize_equal, Term.realize_var, realize_kcoT, realize_dcoT]
    constructor
    · intro hz
      refine ⟨Fin.append (Fin.append (fun i => z (Fin.castAdd (m + m) i))
        (p₀ fun i => z (Fin.castAdd (m + m) i))) (fun j => z (Fin.natAdd n j)), ⟨?_, ?_⟩, ?_⟩
      · simp only [Fin.append_left, Fin.append_right]
      · intro j
        simp only [Fin.append_left, Fin.append_right]
        have h1 := congrFun hz (Fin.castAdd m j)
        have h2 := congrFun hz (Fin.natAdd m j)
        simp only [p, Fin.append_left, Fin.append_right] at h1 h2
        exact ⟨h1, h2⟩
      · funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [f]
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      have hx : (fun i => (v ∘ f) (Fin.castAdd (m + m) i)) =
          fun i => v (Fin.castAdd (m + m) (Fin.castAdd m i)) := by funext i; simp [f]
      have hp : p₀ (fun i => v (Fin.castAdd (m + m) (Fin.castAdd m i))) =
          fun j => v (Fin.castAdd (m + m) (Fin.natAdd n j)) := hv1.symm
      show (fun j => (v ∘ f) (Fin.natAdd n j)) = p (fun i => (v ∘ f) (Fin.castAdd (m + m) i))
      rw [hx]
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [p, Fin.append_left, hp, Function.comp_apply, f, Fin.append_right]
        exact (hv2 j).1
      · simp only [p, Fin.append_right, hp, Function.comp_apply, f]
        exact (hv2 j).2
  · -- the fibers
    rw [FForm.realize_exVs]
    simp only [θ, FForm.realize_conj, FForm.realize_allOf, List.forall_mem_ofFn_iff,
      FForm.realize_rename]
    have hcomp : ∀ ys : Fin m → M, (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘ r) =
        Fin.append (Fin.append x' ys) c := by
      intro ys
      rw [comp_layout, ← Function.comp_assoc, ← Function.comp_assoc]
      have e1 : (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘ Fin.castAdd m) =
          Fin.append (Fin.append x' (p x)) c := funext fun i => Fin.append_left _ _ i
      have e2 : (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘ W) = ys :=
        funext fun i => Fin.append_right _ _ i
      rw [e1, e2, vec_posX, vec_posC]
    have hW : ∀ (ys : Fin m → M) (j : Fin m),
        (FForm.equal (.varV (W j)) (mulV hT.terms (.varV (Kp j)) (.varV (Dp j))) :
          FForm L N 0).Realize (Fin.append (Fin.append (Fin.append x' (p x)) c) ys) Fin.elim0 ↔
          ys j = p₀ x j := by
      intro ys j
      show FTerm.realize _ _ (.varV (W j)) = FTerm.realize _ _ (mulV hT.terms _ _) ↔ _
      rw [realize_mulV]
      show Fin.append (Fin.append (Fin.append x' (p x)) c) ys (W j) =
        Fin.append (Fin.append (Fin.append x' (p x)) c) ys (Kp j) *
          Fin.append (Fin.append (Fin.append x' (p x)) c) ys (Dp j) ↔ _
      have e1 : Fin.append (Fin.append (Fin.append x' (p x)) c) ys (Kp j) = D.kco (p₀ x j) := by
        show (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘ Fin.castAdd m ∘
          posY n (m + m) q) (Fin.castAdd m j) = _
        rw [← Function.comp_assoc, show (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘
          Fin.castAdd m) = Fin.append (Fin.append x' (p x)) c from
            funext fun i => Fin.append_left _ _ i, vec_posY]
        simp only [p, Fin.append_left]
      have e2 : Fin.append (Fin.append (Fin.append x' (p x)) c) ys (Dp j) = D.dco (p₀ x j) := by
        show (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘ Fin.castAdd m ∘
          posY n (m + m) q) (Fin.natAdd m j) = _
        rw [← Function.comp_assoc, show (Fin.append (Fin.append (Fin.append x' (p x)) c) ys ∘
          Fin.castAdd m) = Fin.append (Fin.append x' (p x)) c from
            funext fun i => Fin.append_left _ _ i, vec_posY]
        simp only [p, Fin.append_right]
      rw [e1, e2, D.kco_mul_dco (hmem x j), show Fin.append (Fin.append (Fin.append x' (p x)) c)
        ys (W j) = ys j from Fin.append_right _ _ j]
    simp only [hW, hcomp, Function.comp_id]
    constructor
    · rintro ⟨ys, hys, h⟩
      rw [show ys = p₀ x from funext hys] at h
      exact (hpp x x').mpr ((hfib x x').mp h)
    · intro h
      exact ⟨p₀ x, fun j => rfl, (hfib x x').mpr ((hpp x x').mp h)⟩

end TKVFModel

end PseudoExp.Section2
