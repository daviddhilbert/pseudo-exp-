module

public import PseudoExpSection3.Thm38Data

/-!
# Theorem 3.8: the special bijection `T_1` on the first coordinate

The data of the global scheme (`Thm38Data`) are made `rv`-contractible in the parameter by one
special bijection `T_1` on the `rv`-disc of the first coordinate (`exists_T1`). For two points of
the disc whose images under `T_1` lie in the same polydisc, the stages of the scheme then have the
same polydiscs, frozen coordinates and loci, the same options work, the parameters of the options
have the same `KΔ`-valued subterms, and `G(a, d, c)` is the same (`DataEq`). The first three give
the uniformity needed to glue (`DataEq.unif`).
-/

public section

set_option linter.unusedSectionVars false

namespace PseudoExp.Section2

open FirstOrder FirstOrder.Language Structure GeneralizedEuler.Section2 Calc

universe u

variable {L : Language.{u, u}} {T : L.Theory} {E : Type u} [Field E] {hT : Hypogenous T E}
  {Texp : (Lexp L).Theory} {hexp : Epigenous T Texp hT.terms}
  {M : Type u} [Field M] [LinearOrder M] [IsStrictOrderedRing M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M]

namespace TKVFModel

open SignedValuedData

variable {D : TKVFModel hT hexp M}

open Classical

variable {S : Set M}

/-- The `ζ`-subterms of a term that `ltPart` replaces by variables. -/
@[expose] noncomputable def zetas {β : Type*} (e : (LTK L).Term β) : List ((LTK L).Term β) :=
  ((ltPart e).varFinset.toList).filterMap Sum.getRight?

theorem isZetaTerm_of_mem_varFinset {β : Type*} :
    ∀ (e : (LTK L).Term β) {t : (LTK L).Term β}, Sum.inr t ∈ (ltPart e).varFinset → IsZetaTerm t
  | .var b, t, h => by simp [ltPart, Term.varFinset] at h
  | .func (Sum.inl f) ts, t, h => by
    simp only [ltPart, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    obtain ⟨i, hi⟩ := h
    exact isZetaTerm_of_mem_varFinset (ts i) hi
  | .func (Sum.inr s) ts, t, h => by
    simp only [ltPart, Term.varFinset, Finset.mem_singleton, Sum.inr.injEq] at h
    subst h
    exact ⟨_, s, ts, rfl⟩

theorem isZetaTerm_of_mem_zetas {β : Type*} {e t : (LTK L).Term β} (h : t ∈ zetas e) :
    IsZetaTerm t := by
  simp only [zetas, List.mem_filterMap, Finset.mem_toList] at h
  obtain ⟨q, hq, ht⟩ := h
  rcases q with q | q
  · simp at ht
  · simp only [Sum.getRight?_inr, Option.some.injEq] at ht
    subst ht
    exact isZetaTerm_of_mem_varFinset e hq

namespace Sch

variable {N ℓ m : ℕ}

/-- The data of a scheme, as one list of definable functions. -/
@[expose] noncomputable def dataList (ρ : D.Sch S N ℓ) {P' : Set (Fin N → M)} (hP' : D.TKDef S P')
    {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr))
    {s₀ : M} (hs₀ : s₀ ∈ S) : List (Σ m' : ℕ, {τ : (Fin (1 + m') → M) → M // D.TKFun1 S τ}) :=
  (List.ofFn fun k : Fin ℓ => ⟨N + ℓ, indic s₀ (ρ.Z1 P' k), tkFun1_indic hs₀ (tkDef_Z1 hP' k)⟩) ++
  (List.ofFn fun k : Fin ℓ => List.ofFn fun j : Fin (N + ℓ) =>
    (⟨N + ℓ, indic s₀ (ρ.Z2 P' k j), tkFun1_indic hs₀ (tkDef_Z2 hP' k j)⟩ :
      Σ m' : ℕ, {τ : (Fin (1 + m') → M) → M // D.TKFun1 S τ})).flatten ++
  (List.ofFn fun k : Fin ℓ => ⟨N + ℓ, indic s₀ (ρ.Z3 P' k), tkFun1_indic hs₀ (tkDef_Z3 hP' k)⟩) ++
  (List.ofFn fun k : Fin ℓ => (ρ.opts k).map fun o =>
    (⟨N + ℓ, indic s₀ (ρ.Z4 P' k o), tkFun1_indic hs₀ (tkDef_Z4 hP' k o)⟩ :
      Σ m' : ℕ, {τ : (Fin (1 + m') → M) → M // D.TKFun1 S τ})).flatten ++
  (List.ofFn fun k : Fin ℓ => ((ρ.opts k).map fun o => (List.ofFn fun j : Fin o.r =>
    (zetas (o.e j)).map fun t =>
      (⟨N + ℓ, Sch.F5 (D := D) t, tkFun1_F5 t⟩ :
        Σ m' : ℕ, {τ : (Fin (1 + m') → M) → M // D.TKFun1 S τ})).flatten).flatten).flatten ++
  [⟨(N + ℓ) + m, ρ.FG P' τ', tkFun1_FG hP' hτ'⟩]

/-- **What `T_1` achieves**: the data of the scheme agree at `a` and `a'`. -/
structure DataEq (ρ : D.Sch S N ℓ) (P' : Set (Fin N → M)) (τ' : M → (Fin N → M) → (Fin m → M) → M)
    (a a' : M) : Prop where
  e1 : ∀ (k : Fin ℓ) (d : Fin (N + ℓ) → M), (∀ j, D.lg (d j) = d j) →
    ((∃ x, x ∈ ρ.stage P' k a ∧ D.lgv x = d) ↔ (∃ x, x ∈ ρ.stage P' k a' ∧ D.lgv x = d))
  e2 : ∀ (k : Fin ℓ) (j : Fin (N + ℓ)) (d : Fin (N + ℓ) → M), (∀ j, D.lg (d j) = d j) →
    (j ∈ D.frozen (ρ.stage P' k a) d ↔ j ∈ D.frozen (ρ.stage P' k a') d)
  e3 : ∀ (k : Fin ℓ) (d : Fin (N + ℓ) → M), (∀ j, D.lg (d j) = d j) →
    ((∃ x, x ∈ D.rvHull (ρ.stage P' k a) ∧ x ∈ fib (ρ.comps k).loc (fun _ => a) ∧ D.lgv x = d) ↔
      (∃ x, x ∈ D.rvHull (ρ.stage P' k a') ∧ x ∈ fib (ρ.comps k).loc (fun _ => a') ∧
        D.lgv x = d))
  e4 : ∀ (k : Fin ℓ), ∀ o ∈ ρ.opts k, ∀ d : Fin (N + ℓ) → M, (∀ j, D.lg (d j) = d j) →
    ((∃ x, x ∈ D.rvHull (ρ.stage P' k a) ∧ D.lgv x = d ∧
        D.OptWorks o a (ρ.stage P' k a) ((ρ.comps k).at' (fun _ => a)) x) ↔
      (∃ x, x ∈ D.rvHull (ρ.stage P' k a') ∧ D.lgv x = d ∧
        D.OptWorks o a' (ρ.stage P' k a') ((ρ.comps k).at' (fun _ => a')) x))
  e5 : ∀ (k : Fin ℓ), ∀ o ∈ ρ.opts k, ∀ j : Fin o.r, ∀ t ∈ zetas (o.e j),
    ∀ d : Fin (N + ℓ) → M, (∀ j, D.lg (d j) = d j) →
    (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => a) d))) =
      (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => a') d)))
  e6 : ∀ (d : Fin (N + ℓ) → M) (c : Fin m → M), (∀ j, D.lg (d j) = d j) →
    (∀ j, D.lg (c j) = c j) →
    ρ.FG P' τ' (Fin.append (fun _ => a) (Fin.append d c)) =
      ρ.FG P' τ' (Fin.append (fun _ => a') (Fin.append d c))

theorem FG_mem_KΔ (ρ : D.Sch S N ℓ) (P' : Set (Fin N → M))
    (τ' : M → (Fin N → M) → (Fin m → M) → M) (v : Fin (1 + ((N + ℓ) + m)) → M) :
    ρ.FG P' τ' v ∈ D.KΔ := by
  simp only [FG]
  split_ifs with h
  · obtain ⟨y, -, -, hr⟩ := h.exists.choose_spec
    rw [show h.exists.choose = Sum.elim v (fun _ : Unit => h.exists.choose) (Sum.inr ()) from rfl,
      hr]
    exact D.lg_mem_KΔ _
  · exact D.zero_mem_KΔ

/-- **The special bijection `T_1`.** -/
theorem exists_T1 (H : D.Hyp38 S) {w0 : M} (hw0 : w0 ∈ D.KΔ) {Xd : Set (Fin 1 → M)}
    (hXdS : D.TKDef S Xd) (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w0) (ρ : D.Sch S N ℓ)
    {P' : Set (Fin N → M)} (hP' : D.TKDef S P') {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)) :
    ∃ (ℓ₁ : ℕ) (T₁ : List (SComp M (1 + ℓ₁))), AppendForm T₁ ∧ D.Valid S (padTo ℓ₁ Xd) T₁ ∧
      ∀ x ∈ Xd, ∀ x' ∈ Xd,
        D.lgv (D.chainFun T₁ (padPt ℓ₁ x)) = D.lgv (D.chainFun T₁ (padPt ℓ₁ x')) →
        ρ.DataEq P' τ' (x 0) (x' 0) := by
  obtain ⟨s₀, hs₀, h0, -⟩ := H.h34.gamma
  obtain ⟨ℓ₁, T₁, hAF, hT, hc⟩ := H.h34.base_list H.cont hw0 hXdS hXd (ρ.dataList hP' hτ' hs₀)
  refine ⟨ℓ₁, T₁, hAF, hT, fun x hx x' hx' hl => ?_⟩
  have key := fun t ht c hc' => hc t ht c hc' x hx x' hx' hl
  have hx0 : x = fun _ => x 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  have hx0' : x' = fun _ => x' 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  refine ⟨fun k d hd => ?_, fun k j d hd => ?_, fun k d hd => ?_, fun k o ho d hd => ?_,
    fun k o ho j t ht d hd => ?_, fun d c hd hc' => ?_⟩
  · have := lg_indic_eq h0 (key ⟨N + ℓ, indic s₀ (ρ.Z1 P' k), _⟩ (by
      simp only [dataList, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨k, rfl⟩)))))) d hd)
    simpa [Z1] using this
  · have := lg_indic_eq h0 (key ⟨N + ℓ, indic s₀ (ρ.Z2 P' k j), _⟩ (by
      simp only [dataList, List.mem_append]
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)))))) d hd)
    simpa [Z2] using this
  · have := lg_indic_eq h0 (key ⟨N + ℓ, indic s₀ (ρ.Z3 P' k), _⟩ (by
      simp only [dataList, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨k, rfl⟩))))) d hd)
    simpa [Z3] using this
  · have := lg_indic_eq h0 (key ⟨N + ℓ, indic s₀ (ρ.Z4 P' k o), _⟩ (by
      simp only [dataList, List.mem_append]
      refine Or.inl (Or.inl (Or.inr (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, List.mem_map_of_mem ho⟩)))) d hd)
    simpa [Z4] using this
  · have h1 := key ⟨N + ℓ, Sch.F5 (D := D) t, tkFun1_F5 t⟩ (by
      simp only [dataList, List.mem_append]
      refine Or.inl (Or.inr (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩,
        List.mem_flatten.mpr ⟨_, List.mem_map_of_mem ho, List.mem_flatten.mpr
          ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_map_of_mem ht⟩⟩⟩))) d hd
    simp only [F5, pa_append, pc_append] at h1
    have hz := isZetaTerm_of_mem_zetas ht
    let _ := D.toLTKStructure
    have hK := realize_zeta_mem_KΔ (D := D) (Sum.elim Subtype.val (Sum.elim (fun _ : Fin 1 => x 0) d)) hz
    have hK' := realize_zeta_mem_KΔ (D := D)
      (Sum.elim Subtype.val (Sum.elim (fun _ : Fin 1 => x' 0) d)) hz
    rw [D.toSignedValuedData.lg_of_mem_KΔ hK, D.toSignedValuedData.lg_of_mem_KΔ hK'] at h1
    exact h1
  · have hcd : ∀ j, D.lg (Fin.append d c j) = Fin.append d c j := fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [hd i]
      · simp [hc' i]
    have h1 := key ⟨(N + ℓ) + m, ρ.FG P' τ', tkFun1_FG hP' hτ'⟩ (by
      simp only [dataList, List.mem_append]
      exact Or.inr (List.mem_singleton.mpr rfl)) (Fin.append d c) hcd
    rw [D.toSignedValuedData.lg_of_mem_KΔ (FG_mem_KΔ _ _ _ _),
      D.toSignedValuedData.lg_of_mem_KΔ (FG_mem_KΔ _ _ _ _)] at h1
    rw [← hx0, ← hx0']
    exact h1

/-- **Uniformity from `T_1`**: if `ρ` works at `a` and at `a'` and their data agree, the stage `k`
of the scheme at `a` and at `a'` have the same polydiscs, frozen coordinates and loci. -/
theorem DataEq.unif {ρ : D.Sch S N ℓ} {P' : Set (Fin N → M)}
    {τ' : M → (Fin N → M) → (Fin m → M) → M} {w0 a a' : M} (hE : ρ.DataEq P' τ' a a')
    (hW' : ρ.W P' τ' w0 (fun _ => a')) (k : Fin ℓ) :
    (∀ x ∈ ρ.stage P' k a, ∃ x' ∈ ρ.stage P' k a', D.lgv x' = D.lgv x) ∧
    (∀ w, D.frozen (ρ.stage P' k a) w = D.frozen (ρ.stage P' k a') w) ∧
    (∀ x x', x ∈ D.rvHull (ρ.stage P' k a) → x' ∈ D.rvHull (ρ.stage P' k a') →
      D.lgv x = D.lgv x' →
      (x ∈ fib (ρ.comps k).loc (fun _ => a) → x' ∈ fib (ρ.comps k).loc (fun _ => a'))) := by
  have hlgK : ∀ x : Fin (N + ℓ) → M, ∀ j, D.lg (D.lgv x j) = D.lgv x j := fun x j => D.lg_lg _
  refine ⟨fun x hx => ?_, fun w => ?_, fun x x' hx hx' hl hxL => ?_⟩
  · obtain ⟨x', hx', hl⟩ := (hE.e1 k (D.lgv x) (hlgK x)).mp ⟨x, hx, rfl⟩
    exact ⟨x', hx', hl⟩
  · ext j
    by_cases hw : ∀ j, D.lg (w j) = w j
    · exact hE.e2 k j w hw
    · -- no point of either stage lies over `w`
      push Not at hw
      obtain ⟨j₀, hj₀⟩ := hw
      have hno : ∀ X : Set (Fin (N + ℓ) → M), j ∈ D.frozen X w := by
        intro X y _ hyw
        exact absurd (by rw [← hyw]; exact D.lg_lg _) hj₀
      exact ⟨fun _ => hno _, fun _ => hno _⟩
  · obtain ⟨x'', hx''H, hx''L, hl''⟩ := (hE.e3 k (D.lgv x) (hlgK x)).mp ⟨x, hx, hxL, rfl⟩
    -- the stage of the scheme at `a'` satisfies the geometric conditions
    obtain ⟨-, hgeo, -, -⟩ := hW'
    rw [famGeoValid_iff, fib_fam0] at hgeo
    have hgeo' : D.GeoValid (padTo ℓ P') (ρ.inst (fun _ => a')) := hgeo
    have hk : (k : ℕ) < (ρ.inst (fun _ => a')).length := by simp [inst, list]
    have hc := hgeo'.getElem hk
    have hck : (ρ.inst (fun _ => a'))[(k : ℕ)] = (ρ.comps k).at' (fun _ => a') := by
      simp [inst, list]
    rw [hck, ← fib_img] at hc
    have hsat := hc.locus_sat x'' hx''L hx''H
    apply hsat
    obtain ⟨x₀, hx₀, hl₀, -⟩ := hx''H
    have hmem : x' ∈ D.lgFiber (D.rvHull (ρ.stage P' k a')) (D.lgv x₀) :=
      ⟨hx', hl.symm.trans (hl''.symm.trans hl₀)⟩
    rw [lgFiber_rvHull hx₀] at hmem
    rw [hullPolydisc_congr _ hl₀]
    exact hmem

end Sch

end TKVFModel

end PseudoExp.Section2
