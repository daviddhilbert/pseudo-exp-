module

public import PseudoExpSection3.Thm38Blocks

/-!
# Theorem 3.8: making the data of the scheme `rv`-contractible in the parameter

In the proof of Theorem 3.8 the base case is applied once more, to the first coordinate, for the
"top terms" of the formulas that describe the special bijections `R_a` uniformly. Here these are
definable functions of the parameter `a` and of parameters `c` in `KΔ`: indicators of the polydiscs,
frozen coordinates and loci of the stages of the scheme, indicators of its options, the
`KΔ`-valued subterms of the parameters of the options, and the contraction `G(a, d, c)` of
`τ(a, -, c)`. After a special bijection `T_1` on the `rv`-disc, all of them are constant on the
preimages of its polydiscs.

* `Hyp34.base_list`: the base case of Theorem 3.8 for finitely many functions at once.
* `indic`, `lg_indic_eq`: indicators of definable sets, with values `0` and a fixed `s₀ ∈ S`.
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

/-- **The base case of Theorem 3.8 for finitely many functions at once.** -/
theorem Hyp34.base_list (H : D.Hyp34 S) (hcont : TermContinuity hT) {w : M} (hw : w ∈ D.KΔ)
    {Xd : Set (Fin 1 → M)} (hXdS : D.TKDef S Xd) (hXd : ∀ x, x ∈ Xd ↔ D.lg (x 0) = w) :
    ∀ l : List (Σ m : ℕ, {τ : (Fin (1 + m) → M) → M // D.TKFun1 S τ}),
    ∃ (ℓ₁ : ℕ) (T₁ : List (SComp M (1 + ℓ₁))), AppendForm T₁ ∧ D.Valid S (padTo ℓ₁ Xd) T₁ ∧
      ∀ t ∈ l, ∀ c : Fin t.1 → M, (∀ j, D.lg (c j) = c j) → ∀ x ∈ Xd, ∀ x' ∈ Xd,
        D.lgv (D.chainFun T₁ (padPt ℓ₁ x)) = D.lgv (D.chainFun T₁ (padPt ℓ₁ x')) →
        D.lg (t.2.1 (Fin.append x c)) = D.lg (t.2.1 (Fin.append x' c))
  | [] => ⟨0, [], ⟨rfl, fun k hk => absurd hk (by simp)⟩, trivial,
      fun t ht => absurd ht List.not_mem_nil⟩
  | t :: l => by
    obtain ⟨ℓ₁, T₁, hAF, hT₁, h₁⟩ := Hyp34.base_list H hcont hw hXdS hXd l
    obtain ⟨K', Y, φ, hR, hc⟩ := H.base hcont hw hXdS hXd hT₁ t.2.2
    have hR₀ : D.Reach S Xd (D.chainFun T₁ '' padTo ℓ₁ Xd) (D.chainFun T₁ ∘ padPt ℓ₁ ∘ id) :=
      Reach.refl.step hAF hT₁
    obtain ⟨ℓ₂, T₂, σ, hAF₂, hT₂, hT₂v⟩ := (hR₀.trans hR).flatten
    refine ⟨ℓ₂, T₂, hAF₂, hT₂, fun t' ht' c hcK x hx x' hx' hl => ?_⟩
    rw [hT₂v x hx, hT₂v x' hx', lgv_comp_equiv_iff] at hl
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hc c hcK x hx x' hx' hl
    · have hl₁ := hR.injOn_lgv.2 _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨x', hx', rfl⟩, rfl⟩ hl
      exact h₁ t' ht' c hcK x hx x' hx' hl₁

/-! ### Indicators -/

/-- The indicator of a set, with values `s₀` and `0`. -/
@[expose] noncomputable def indic {α : Type*} (s₀ : M) (Z : Set (α → M)) : (α → M) → M :=
  fun v => if v ∈ Z then s₀ else 0

theorem tkFun1_indic {α : Type*} [Finite α] {s₀ : M} (hs₀ : s₀ ∈ S) {Z : Set (α → M)}
    (hZ : D.TKDef S Z) : D.TKFun1 S (indic s₀ Z) := by
  let _ := D.toLTKStructure
  exact DefFun1.ite hZ (tkFun1_const hs₀) (tkFun1_zero' (D := D))

theorem lg_indic_eq {α : Type*} {s₀ : M} (hs₀ : s₀ ≠ 0) {Z : Set (α → M)} {v v' : α → M}
    (h : D.lg (indic s₀ Z v) = D.lg (indic s₀ Z v')) : (v ∈ Z ↔ v' ∈ Z) := by
  have hne : D.lg s₀ ≠ D.lg 0 := by
    rw [D.lg_zero]; exact D.lg_ne_zero hs₀
  by_cases hv : v ∈ Z <;> by_cases hv' : v' ∈ Z <;> simp_all [indic]

/-! ### The data of a scheme -/

namespace Sch

variable {N ℓ m : ℕ} (ρ : D.Sch S N ℓ) (P' : Set (Fin N → M))

/-- The parameter `a` read from `Fin.append x c`. -/
@[expose] def pa {m' : ℕ} (v : Fin (1 + m') → M) : M := v (Fin.castAdd m' 0)

/-- The parameters `c` read from `Fin.append x c`. -/
@[expose] def pc {m' : ℕ} (v : Fin (1 + m') → M) : Fin m' → M := fun j => v (Fin.natAdd 1 j)

@[simp] theorem pa_append {m' : ℕ} (x : Fin 1 → M) (c : Fin m' → M) : pa (Fin.append x c) = x 0 := by
  simp [pa]

@[simp] theorem pc_append {m' : ℕ} (x : Fin 1 → M) (c : Fin m' → M) : pc (Fin.append x c) = c := by
  funext j; simp [pc]

theorem tkFun1_pa {m' : ℕ} : D.TKFun1 S (pa (m' := m')) := tkFun1_var _

theorem tkFunV_pc {m' : ℕ} : D.TKFunV S (pc (m' := m')) := tkFunV_comp_map _

/-- The stage-`k` image at the parameter `a`. -/
@[expose] def stage (k : ℕ) (a : M) : Set (Fin (N + ℓ) → M) := fib (ρ.img P' k) (fun _ => a)

/-- There is a point of the stage over `d`. -/
@[expose] def Z1 (k : ℕ) : Set (Fin (1 + (N + ℓ)) → M) :=
  {v | ∃ x, x ∈ ρ.stage P' k (pa v) ∧ D.lgv x = pc v}

/-- The coordinate `j` is frozen in the stage over `d`. -/
@[expose] def Z2 (k : ℕ) (j : Fin (N + ℓ)) : Set (Fin (1 + (N + ℓ)) → M) :=
  {v | j ∈ D.frozen (ρ.stage P' k (pa v)) (pc v)}

/-- The polydisc of the hull over `d` lies in the locus. -/
@[expose] def Z3 (k : Fin ℓ) : Set (Fin (1 + (N + ℓ)) → M) :=
  {v | ∃ x, x ∈ D.rvHull (ρ.stage P' k (pa v)) ∧ x ∈ fib (ρ.comps k).loc (fun _ => pa v) ∧
    D.lgv x = pc v}

/-- The option `o` works over `d`. -/
@[expose] def Z4 (k : Fin ℓ) (o : Opt (L := L) S (N + ℓ)) : Set (Fin (1 + (N + ℓ)) → M) :=
  {v | ∃ x, x ∈ D.rvHull (ρ.stage P' k (pa v)) ∧ D.lgv x = pc v ∧
    D.OptWorks o (pa v) (ρ.stage P' k (pa v)) ((ρ.comps k).at' (fun _ => pa v)) x}

/-- The value of a term at the parameter `a` and the `lg`-data `d`. -/
@[expose] noncomputable def F5 (t : (LTK L).Term (S ⊕ (Fin 1 ⊕ Fin (N + ℓ)))) :
    (Fin (1 + (N + ℓ)) → M) → M :=
  fun v => (letI := D.toLTKStructure; t.realize (Sum.elim Subtype.val (Sum.elim (fun _ => pa v) (pc v))))

/-- The relation defining the contraction `G(a, d, c)`. -/
@[expose] def RG (τ' : M → (Fin N → M) → (Fin m → M) → M) :
    Set (Fin (1 + ((N + ℓ) + m)) ⊕ Unit → M) :=
  {w | ∃ y, y ∈ P' ∧
    D.lgv (D.chainFun (ρ.inst (fun _ => pa (w ∘ Sum.inl))) (padPt ℓ y)) =
      (fun j => pc (w ∘ Sum.inl) (Fin.castAdd m j)) ∧
    w (Sum.inr ()) = D.lg (τ' (pa (w ∘ Sum.inl)) y (fun j => pc (w ∘ Sum.inl) (Fin.natAdd (N + ℓ) j)))}

/-- The contraction `G(a, d, c)`: `lg τ(a, y, c)` for any `y` over `d`. -/
@[expose] noncomputable def FG (τ' : M → (Fin N → M) → (Fin m → M) → M) :
    (Fin (1 + ((N + ℓ) + m)) → M) → M :=
  fun v => if h : ∃! r, Sum.elim v (fun _ => r) ∈ ρ.RG P' τ' then h.exists.choose else 0

variable {ρ P'}

theorem tkDef_stage_fam (hP' : D.TKDef S P') (k : ℕ) {m' : ℕ} :
    D.TKDef S {w : Fin (1 + m') ⊕ Fin (N + ℓ) → M |
      w ∘ Sum.inr ∈ ρ.stage P' k (pa (w ∘ Sum.inl))} := by
  have hu : D.TKFunV S fun w : Fin (1 + m') ⊕ Fin (N + ℓ) → M =>
      (fun _ : Fin 1 => pa (w ∘ Sum.inl)) :=
    tkFunV_of_coords fun _ => tkFun1_pa.comp_fun (tkFunV_comp_map Sum.inl)
  exact tkDef_mem_fib (ρ.tkDef_img hP' k) hu (tkFunV_comp_map _)

theorem tkDef_Z1 (hP' : D.TKDef S P') (k : ℕ) : D.TKDef S (ρ.Z1 P' k) := by
  have h1 := tkDef_stage_fam (ρ := ρ) hP' k (m' := N + ℓ)
  have h2 : D.TKDef S {w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M |
      D.lgv (w ∘ Sum.inr) = pc (w ∘ Sum.inl)} :=
    tkDef_eqV (tkFunV_comp_map Sum.inr).lgv ((tkFunV_comp_map Sum.inl).comp tkFunV_pc)
  exact tkDef_exists (R := fun v x => x ∈ ρ.stage P' k (pa v) ∧ D.lgv x = pc v) (h1.inter h2)

theorem tkDef_Z2 (hP' : D.TKDef S P') (k : ℕ) (j : Fin (N + ℓ)) : D.TKDef S (ρ.Z2 P' k j) := by
  have hu : D.TKFunV S fun v : Fin (1 + (N + ℓ)) → M => (fun _ : Fin 1 => pa v) :=
    tkFunV_of_coords fun _ => tkFun1_pa
  exact tkDef_fib_frozen (ρ.tkDef_img hP' k) j hu tkFunV_pc

theorem tkDef_Z3 (hP' : D.TKDef S P') (k : Fin ℓ) : D.TKDef S (ρ.Z3 P' k) := by
  have hu : D.TKFunV S fun w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M =>
      (fun _ : Fin 1 => pa (w ∘ Sum.inl)) :=
    tkFunV_of_coords fun _ => tkFun1_pa.comp_fun (tkFunV_comp_map Sum.inl)
  have h1 := tkDef_fib_rvHull (ρ.tkDef_img hP' k) hu (tkFunV_comp_map Sum.inr)
  have h2 := tkDef_mem_fib (ρ.loc_def k) hu (tkFunV_comp_map Sum.inr)
  have h3 : D.TKDef S {w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M |
      D.lgv (w ∘ Sum.inr) = pc (w ∘ Sum.inl)} :=
    tkDef_eqV (tkFunV_comp_map Sum.inr).lgv ((tkFunV_comp_map Sum.inl).comp tkFunV_pc)
  exact tkDef_exists (R := fun v x => x ∈ D.rvHull (ρ.stage P' k (pa v)) ∧
    x ∈ fib (ρ.comps k).loc (fun _ => pa v) ∧ D.lgv x = pc v) (h1.inter (h2.inter h3))

theorem tkDef_Z4 (hP' : D.TKDef S P') (k : Fin ℓ) (o : Opt (L := L) S (N + ℓ)) :
    D.TKDef S (ρ.Z4 P' k o) := by
  have hu : D.TKFunV S fun w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M =>
      (fun _ : Fin 1 => pa (w ∘ Sum.inl)) :=
    tkFunV_of_coords fun _ => tkFun1_pa.comp_fun (tkFunV_comp_map Sum.inl)
  have h1 := tkDef_fib_rvHull (ρ.tkDef_img hP' k) hu (tkFunV_comp_map Sum.inr)
  have h2 : D.TKDef S {w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M |
      D.lgv (w ∘ Sum.inr) = pc (w ∘ Sum.inl)} :=
    tkDef_eqV (tkFunV_comp_map Sum.inr).lgv ((tkFunV_comp_map Sum.inl).comp tkFunV_pc)
  have h3 := tkDef_optWorks o (ρ.tkDef_img hP' k) (ρ.comps k) (ρ.loc_def k) (ρ.foc_def k)
  have hmap : D.TKFunV S fun w : Fin (1 + (N + ℓ)) ⊕ Fin (N + ℓ) → M =>
      (Sum.elim (fun _ : Fin 1 => pa (w ∘ Sum.inl)) (w ∘ Sum.inr) : Fin 1 ⊕ Fin (N + ℓ) → M) :=
    tkFunV_elim hu (tkFunV_comp_map Sum.inr)
  have h3' := hmap.preimage h3
  exact tkDef_exists (R := fun v x => x ∈ D.rvHull (ρ.stage P' k (pa v)) ∧ D.lgv x = pc v ∧
    D.OptWorks o (pa v) (ρ.stage P' k (pa v)) ((ρ.comps k).at' (fun _ => pa v)) x)
    (h1.inter (h2.inter h3'))

theorem tkFun1_F5 (t : (LTK L).Term (S ⊕ (Fin 1 ⊕ Fin (N + ℓ)))) :
    D.TKFun1 S (Sch.F5 (D := D) t) := by
  have hmap : D.TKFunV S fun v : Fin (1 + (N + ℓ)) → M =>
      (Sum.elim (fun _ : Fin 1 => pa v) (pc v) : Fin 1 ⊕ Fin (N + ℓ) → M) :=
    tkFunV_elim (tkFunV_of_coords fun _ => tkFun1_pa) tkFunV_pc
  exact (tkFun1_termS t).comp_fun hmap

theorem tkFun1_FG (hP' : D.TKDef S P') {τ' : M → (Fin N → M) → (Fin m → M) → M}
    (hτ' : D.TKFun1 S fun v : (Fin 1 ⊕ Fin N) ⊕ Fin m → M =>
      τ' (v (Sum.inl (Sum.inl 0))) (v ∘ Sum.inl ∘ Sum.inr) (v ∘ Sum.inr)) :
    D.TKFun1 S (ρ.FG P' τ') := by
  let _ := D.toLTKStructure
  refine defFun1_uniqueOrZero ?_ (tkFun1_zero' (D := D))
  -- the relation, with `y` as an existential block
  have hv : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      x ∘ Sum.inl ∘ Sum.inl := tkFunV_comp_map _
  have hy : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M => x ∘ Sum.inr :=
    tkFunV_comp_map _
  have hu : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      (fun _ : Fin 1 => pa (x ∘ Sum.inl ∘ Sum.inl)) :=
    tkFunV_of_coords fun _ => tkFun1_pa.comp_fun hv
  have hch := tkFunV_famChainFun ρ.list fun c hc => ρ.mem_list hc
  have hchy : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      D.chainFun (ρ.inst (fun _ => pa (x ∘ Sum.inl ∘ Sum.inl))) (padPt ℓ (x ∘ Sum.inr)) :=
    (tkFunV_elim hu (hy.comp (tkFunV_padPt ℓ))).comp hch
  have hd : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      (fun j => pc (x ∘ Sum.inl ∘ Sum.inl) (Fin.castAdd m j)) :=
    tkFunV_of_coords fun j => (tkFunV_pc.coord _).comp_fun hv
  have hc : D.TKFunV S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      (fun j => pc (x ∘ Sum.inl ∘ Sum.inl) (Fin.natAdd (N + ℓ) j)) :=
    tkFunV_of_coords fun j => (tkFunV_pc.coord _).comp_fun hv
  have hτy : D.TKFun1 S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      τ' (pa (x ∘ Sum.inl ∘ Sum.inl)) (x ∘ Sum.inr)
        (fun j => pc (x ∘ Sum.inl ∘ Sum.inl) (Fin.natAdd (N + ℓ) j)) :=
    hτ'.comp_fun (tkFunV_elim (tkFunV_elim hu hy) hc)
  have hr : D.TKFun1 S fun x : (Fin (1 + ((N + ℓ) + m)) ⊕ Unit) ⊕ Fin N → M =>
      x (Sum.inl (Sum.inr ())) := tkFun1_var _
  exact tkDef_exists (R := fun w y => y ∈ P' ∧
    D.lgv (D.chainFun (ρ.inst (fun _ => pa (w ∘ Sum.inl))) (padPt ℓ y)) =
      (fun j => pc (w ∘ Sum.inl) (Fin.castAdd m j)) ∧
    w (Sum.inr ()) = D.lg (τ' (pa (w ∘ Sum.inl)) y
      (fun j => pc (w ∘ Sum.inl) (Fin.natAdd (N + ℓ) j))))
    ((hy.preimage hP').inter ((tkDef_eqV hchy.lgv hd).inter (tkDef_eq hr hτy.lg)))

end Sch

end TKVFModel

end PseudoExp.Section2
