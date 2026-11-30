module

public import PseudoExpSection4.ContrExist

/-!
# Standard contractions of `RV`-pullbacks

* `Hyp4K.gclsR_eq_of_span_shift`: two `RV`-pullbacks parametrized compatibly, the degrees of the
  first exceeding those of the second by `δ`, have graded classes differing by `X^δ`.
* `Hyp4K.gclsR_union_of_sat`: the graded class is additive on a partition of an `RV`-pullback into
  unions of its polydiscs.
* `Hyp4X.contrVal_of_isRVPullback`: an `RV`-pullback with graded `KΔ`-coordinates is contracted by
  the steps that do nothing on the fibers (they are already `RV`-pullbacks), and its standard
  contraction has the class `τG` of the set itself (degrees of the polydiscs plus the degrees of
  the points).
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

theorem gclsR_coeff (H : D.Hyp4K S) {N : ℕ} (Y : Set (Fin N → M)) (k : ℕ) :
    (gclsR H.vdd Y).coeff k = H.vdd.cls (D.toK (codesOf D Y Y k)) := by
  rw [gclsR, finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro hk
    rw [if_pos rfl]
    have : N < k := by simpa using hk
    rw [codesOf_eq_empty this]
    first | exact H.cls_empty _ | exact (H.cls_empty _).symm

/-- **Compatible parametrizations, with a shift of the degrees by `δ`.** -/
theorem Hyp4K.gclsR_eq_of_span_shift (H : D.Hyp4K S) {a N N' : ℕ} {A : Set (Fin a → M)}
    {Xs : Set (Fin N → M)} {Ys : Set (Fin N' → M)} (hA : D.TKDef S A) (hX : D.TKDef S Xs)
    (hY : D.TKDef S Ys) {α : (Fin a → M) → (Fin N → M)} {β : (Fin a → M) → (Fin N' → M)}
    (hα : D.TKFunV S α) (hβ : D.TKFunV S β) (hαb : α '' A = Xs) (hβb : β '' A = Ys)
    (hlv : ∀ x ∈ A, ∀ x' ∈ A, D.lgv (α x) = D.lgv (α x') ↔ D.lgv (β x) = D.lgv (β x'))
    (δ : ℕ) (hdeg : ∀ x ∈ A, (frozenFS D Ys (β x))ᶜ.card + δ = (frozenFS D Xs (α x))ᶜ.card) :
    gclsR H.vdd Xs = X ^ δ * gclsR H.vdd Ys := by
  have hS := H.closed
  ext k
  rw [gclsR_coeff H, coeff_X_pow_mul', gclsR_coeff H]
  split_ifs with hk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + δ := ⟨k - δ, by omega⟩
    rw [Nat.add_sub_cancel]
    -- the graph of the correspondence of codes
    let G : Set (Fin (N + N + N + (N' + N' + N')) → M) :=
      {z | ∃ x ∈ A, (frozenFS D Ys (β x))ᶜ.card = j ∧
        Fin.append (codeF D (frozenFS D Xs (α x)) (α x)) (codeF D (frozenFS D Ys (β x)) (β x)) = z}
    have hGeq : G = ⋃ F ∈ (Finset.univ : Finset (Finset (Fin N))),
        ⋃ F' ∈ Finset.univ.filter (fun F' : Finset (Fin N') => F'ᶜ.card = j),
          (fun x => Fin.append (codeF D F (α x)) (codeF D F' (β x))) ''
            (A ∩ α ⁻¹' patSet (D := D) Xs F ∩ β ⁻¹' patSet (D := D) Ys F') := by
      ext z
      simp only [G, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_inter_iff, Set.mem_preimage, mem_patSet_iff, exists_prop]
      constructor
      · rintro ⟨x, hx, hk, rfl⟩
        exact ⟨_, _, hk, x, ⟨⟨hx, (hαb ▸ Set.mem_image_of_mem α hx), rfl⟩, (hβb ▸ Set.mem_image_of_mem β hx), rfl⟩, rfl⟩
      · rintro ⟨F, F', hk, x, ⟨⟨hx, -, rfl⟩, -, rfl⟩, rfl⟩
        exact ⟨x, hx, hk, rfl⟩
    have hGdef : D.TKDef S G := by
      let _ := D.toLTKStructure
      rw [hGeq]
      refine Set.definable_biUnion_finset (fun F => ?_) _
      refine Set.definable_biUnion_finset (fun F' => ?_) _
      refine FirstOrder.Language.Calc.DefFun.image ?_
        ((hA.inter (hα.preimage (tkDef_patSet hX F))).inter (hβ.preimage (tkDef_patSet hY F')))
      refine tkFunV_of_coords fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact (hα.comp (tkFunV_codeF hS F)).coord i
      · simp only [Fin.append_right]
        exact (hβ.comp (tkFunV_codeF hS F')).coord i
    have hGK : ∀ z ∈ G, ∀ i, z i ∈ D.K := by
      rintro _ ⟨x, -, -, rfl⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; exact codeF_mem_K _ _ _
      · simp only [Fin.append_right]; exact codeF_mem_K _ _ _
    have hX' : D.TKDef S (codesOf D Xs Xs (j + δ)) := tkDef_codesOf hS hX hX _
    have hY' : D.TKDef S (codesOf D Ys Ys j) := tkDef_codesOf hS hY hY j
    have h1 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
        z ∘ Fin.castAdd (N' + N' + N')) G (codesOf D Xs Xs (j + δ)) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, hk, rfl⟩
        refine ⟨α x, (hαb ▸ Set.mem_image_of_mem α hx), (hαb ▸ Set.mem_image_of_mem α hx), by rw [← hdeg x hx, hk], ?_⟩
        funext i; exact (Fin.append_left _ _ i).symm
      · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨x', hx', -, rfl⟩ e
        have e' : codeF D (frozenFS D Xs (α x)) (α x) = codeF D (frozenFS D Xs (α x')) (α x') := by
          funext i; have := congrFun e i; simpa using this
        obtain ⟨-, hl⟩ := codeF_inj e'
        have hl' := (hlv x hx x' hx').mp hl
        show Fin.append _ _ = Fin.append _ _
        rw [e', frozenFS_congr (X := Ys) hl', codeF_congr _ hl']
      · rintro _ ⟨y, hy, -, hk, rfl⟩
        obtain ⟨x, hx, rfl⟩ := (hαb ▸ hy : y ∈ α '' A)
        refine ⟨_, ⟨x, hx, ?_, rfl⟩, by funext i; exact Fin.append_left _ _ i⟩
        have := hdeg x hx; omega
    have h2 : Set.BijOn (fun z : Fin (N + N + N + (N' + N' + N')) → M =>
        z ∘ Fin.natAdd (N + N + N)) G (codesOf D Ys Ys j) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨x, hx, hk, rfl⟩
        exact ⟨β x, (hβb ▸ Set.mem_image_of_mem β hx), (hβb ▸ Set.mem_image_of_mem β hx), hk,
          by funext i; exact (Fin.append_right _ _ i).symm⟩
      · rintro _ ⟨x, hx, -, rfl⟩ _ ⟨x', hx', -, rfl⟩ e
        have e' : codeF D (frozenFS D Ys (β x)) (β x) = codeF D (frozenFS D Ys (β x')) (β x') := by
          funext i; have := congrFun e i; simpa using this
        obtain ⟨-, hl⟩ := codeF_inj e'
        have hl' := (hlv x hx x' hx').mpr hl
        show Fin.append _ _ = Fin.append _ _
        rw [e', frozenFS_congr (X := Xs) hl', codeF_congr _ hl']
      · rintro _ ⟨y, hy, -, hk, rfl⟩
        obtain ⟨x, hx, rfl⟩ := (hβb ▸ hy : y ∈ β '' A)
        exact ⟨_, ⟨x, hx, hk, rfl⟩, by funext i; exact Fin.append_right _ _ i⟩
    rw [← H.cls_eq_of_bijOn hGdef hX' hGK (fun u hu => codesOf_subK hu) _
      (tkFunV_comp_map _) h1,
      ← H.cls_eq_of_bijOn hGdef hY' hGK (fun u hu => codesOf_subK hu) _ (tkFunV_comp_map _) h2]
  · have : codesOf D Xs Xs k = ∅ := by
      ext u
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -, hk', -⟩
      obtain ⟨x₀, hx₀, rfl⟩ := (hαb ▸ hx : x ∈ α '' A)
      have := hdeg x₀ hx₀
      omega
    rw [this]
    exact H.cls_empty _

/-- A part of `Y` that is a union of its polydiscs. -/
def SatIn (D : TKVFModel hT hexp M) {N : ℕ} (Y₀ Y : Set (Fin N → M)) : Prop :=
  Y₀ ⊆ Y ∧ ∀ y ∈ Y₀, ∀ y' ∈ Y, D.lgv y' = D.lgv y → y' ∈ Y₀

theorem frozen_of_satIn {N : ℕ} {Y₀ Y : Set (Fin N → M)} (h : D.SatIn Y₀ Y) {y : Fin N → M}
    (hy : y ∈ Y₀) : D.frozen Y₀ (D.lgv y) = D.frozen Y (D.lgv y) := by
  ext j
  constructor
  · intro hj y' hy' hl; exact hj y' (h.2 y hy y' hy' hl) hl
  · intro hj y' hy' hl; exact hj y' (h.1 hy') hl

theorem codesOf_satIn {N : ℕ} {Y₀ Y : Set (Fin N → M)} (h : D.SatIn Y₀ Y) (k : ℕ) :
    codesOf D Y₀ Y₀ k = codesOf D Y Y₀ k := by
  ext u
  constructor
  · rintro ⟨y, hy, -, hk, rfl⟩
    have e : frozenFS D Y₀ y = frozenFS D Y y := by
      ext j; rw [mem_frozenFS, mem_frozenFS, frozen_of_satIn h hy]
    exact ⟨y, h.1 hy, hy, by rw [← e]; exact hk, by rw [e]⟩
  · rintro ⟨y, -, hy, hk, rfl⟩
    have e : frozenFS D Y₀ y = frozenFS D Y y := by
      ext j; rw [mem_frozenFS, mem_frozenFS, frozen_of_satIn h hy]
    exact ⟨y, hy, hy, by rw [e]; exact hk, by rw [e]⟩

/-- **Additivity on unions of polydiscs.** -/
theorem Hyp4K.gclsR_union_of_sat (H : D.Hyp4K S) {N : ℕ} {Y Y₀ Y₁ : Set (Fin N → M)}
    (hY : D.TKDef S Y) (hY₀ : D.TKDef S Y₀) (hY₁ : D.TKDef S Y₁) (h₀ : D.SatIn Y₀ Y)
    (h₁ : D.SatIn Y₁ Y) (hU : Y = Y₀ ∪ Y₁) (hd : Disjoint Y₀ Y₁) :
    gclsR H.vdd Y = gclsR H.vdd Y₀ + gclsR H.vdd Y₁ := by
  have hS := H.closed
  ext k
  rw [coeff_add, gclsR_coeff H, gclsR_coeff H, gclsR_coeff H, codesOf_satIn h₀,
    codesOf_satIn h₁]
  have hsplit : codesOf D Y Y k = codesOf D Y Y₀ k ∪ codesOf D Y Y₁ k := by
    ext u
    constructor
    · rintro ⟨y, hy, -, hk, rfl⟩
      rw [hU] at hy
      rcases hy with hy | hy
      · exact Or.inl ⟨y, h₀.1 hy, hy, hk, rfl⟩
      · exact Or.inr ⟨y, h₁.1 hy, hy, hk, rfl⟩
    · rintro (⟨y, hy, -, hk, rfl⟩ | ⟨y, hy, -, hk, rfl⟩) <;> exact ⟨y, hy, hy, hk, rfl⟩
  have hdisj : Disjoint (codesOf D Y Y₀ k) (codesOf D Y Y₁ k) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, hy₀, -, rfl⟩ ⟨y', hy', hy₁, -, e⟩
    obtain ⟨-, hl⟩ := codeF_inj e
    exact Set.disjoint_left.mp hd (h₀.2 y hy₀ y' hy' hl) hy₁
  rw [hsplit, H.cls_union (tkDef_codesOf hS hY hY₀ k) (tkDef_codesOf hS hY hY₁ k) hdisj]

/-! ### The trivial step on an `RV`-pullback -/

section Trivial

variable {n₀ m : ℕ} {X : Set (Fin (n₀ + 1 + m) → M)}

/-- The step that does nothing on the fibers. -/
def g0 (n₀ m : ℕ) : (Fin n₀ → M) → (Fin (m + 1) → M) → M := fun _ y => y 0
def h0 (n₀ m : ℕ) : (Fin n₀ → M) → (Fin (m + 1) → M) → (Fin 0 → M) := fun _ _ => Fin.elim0

theorem stepMap_trivial (a : Fin n₀ → M) (y : Fin (m + 1) → M) :
    stepMap (g0 n₀ m) (h0 n₀ m) a y = y := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun t => t.elim0) j
  simp only [stepMap, stepF, g0, h0, Fin.append_left]
  exact Fin.cons_self_tail y ▸ rfl

/-- The slices of an `RV`-pullback are `RV`-pullbacks. -/
theorem isRVPullback_fib1 (hX : D.IsRVPullback X) (a : Fin n₀ → M) :
    D.IsRVPullback (fib1 X a) := by
  intro y hy
  set x : Fin (n₀ + 1 + m) → M := Fin.append (Fin.snoc a (y 0)) (Fin.tail y)
  obtain ⟨F, hF⟩ := hX x hy
  let ι : Fin (m + 1) → Fin (n₀ + 1 + m) := Fin.cases (Fin.castAdd m (Fin.last n₀))
    (fun l => Fin.natAdd (n₀ + 1) l)
  refine ⟨ι ⁻¹' F, ?_⟩
  have hxy : ∀ y' : Fin (m + 1) → M, ∀ j : Fin (m + 1),
      (Fin.append (Fin.snoc a (y' 0)) (Fin.tail y') : Fin (n₀ + 1 + m) → M) (ι j) = y' j := by
    intro y' j; refine Fin.cases ?_ (fun l => ?_) j <;> simp [ι, Fin.tail]
  ext y'
  set x' : Fin (n₀ + 1 + m) → M := Fin.append (Fin.snoc a (y' 0)) (Fin.tail y')
  have hlv : D.lgv y' = D.lgv y ↔ D.lgv x' = D.lgv x := by
    constructor
    · intro h; funext q
      refine Fin.addCases (fun i => ?_) (fun l => ?_) q
      · induction i using Fin.lastCases with
        | last => have := congrFun h 0; simpa [x, x', lgv] using this
        | cast i => simp [x, x', lgv]
      · have := congrFun h l.succ; simpa [x, x', lgv, Fin.tail] using this
    · intro h; funext j
      have := congrFun h (ι j)
      simp only [lgv] at this ⊢
      rwa [show x' (ι j) = y' j from hxy y' j, show x (ι j) = y j from hxy y j] at this
  constructor
  · rintro ⟨hy', hl⟩
    have hmem : x' ∈ D.lgFiber X (D.lgv x) := ⟨hy', hlv.mp hl⟩
    rw [hF] at hmem
    refine ⟨hl, fun j hj => ?_⟩
    have := hmem.2 (ι j) hj
    simp only [lgv] at this ⊢
    rwa [show x' (ι j) = y' j from hxy y' j, show x (ι j) = y j from hxy y j] at this
  · rintro ⟨hl, hfr⟩
    refine ⟨?_, hl⟩
    have hmem : x' ∈ D.rvPolydisc (D.lgv x) F := by
      refine ⟨hlv.mp hl, fun q hq => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun l => ?_) q hq
      · induction i using Fin.lastCases with
        | last =>
          intro h
          have := hfr 0 (by simpa [ι] using h)
          simpa [x, x', lgv] using this
        | cast i =>
          intro h
          have hx := hF ▸ (show x ∈ D.lgFiber X (D.lgv x) from ⟨hy, rfl⟩)
          have := hx.2 _ h
          simpa [x, x', lgv] using this
      · intro h
        have := hfr l.succ (by simpa [ι] using h)
        simpa [x, x', lgv, Fin.tail] using this
    rw [← hF] at hmem
    exact hmem.1

theorem isStep_trivial (hX : D.TKDef S X) (hpb : D.IsRVPullback X) :
    D.IsStep S X (g0 n₀ m) (h0 n₀ m) := by
  refine ⟨?_, fun a y _ y' _ e => ?_, fun a y _ t => t.elim0, fun a => ?_⟩
  · refine tkFunV_of_coords fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun t => t.elim0) j
    simp only [stepMap, stepF, g0, Fin.append_left]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.cons_zero, Fin.append_right]; exact tkFun1_var _
    · simp only [Fin.cons_succ, Fin.tail, Fin.append_right]; exact tkFun1_var _
  · rwa [stepMap_trivial, stepMap_trivial] at e
  · have : stepMap (g0 n₀ m) (h0 n₀ m) a '' fib1 X a = fib1 X a := by
      ext z; simp [stepMap_trivial]
    rw [this]
    exact isRVPullback_fib1 hpb a

end Trivial

section TrivialContr

variable {n₀ m : ℕ}

/-- The parts of a point of `VF^{n₀+1} × KΔ^m`: the first `n₀` coordinates, and the fiber point. -/
def headPt (x : Fin (n₀ + 1 + m) → M) : Fin n₀ → M := fun i => x (Fin.castAdd m i.castSucc)
def fibPt (x : Fin (n₀ + 1 + m) → M) : Fin (m + 1) → M :=
  Fin.cons (x (Fin.castAdd m (Fin.last n₀))) fun l => x (Fin.natAdd (n₀ + 1) l)

theorem fibPt_mem {X : Set (Fin (n₀ + 1 + m) → M)} {x : Fin (n₀ + 1 + m) → M} (hx : x ∈ X) :
    fibPt x ∈ fib1 X (headPt x) := by
  show Fin.append (Fin.snoc (headPt x) (fibPt x 0)) (Fin.tail (fibPt x)) ∈ X
  simp only [fibPt, Fin.cons_zero, Fin.tail_cons]
  show Fin.append (Fin.snoc (fun i => x (Fin.castAdd m i.castSucc)) (x (Fin.castAdd m (Fin.last n₀))))
    (fun l => x (Fin.natAdd (n₀ + 1) l)) ∈ X
  rw [← split_eq x]; exact hx

/-- The image of a point under the trivial contraction, with the flag `f`. -/
def psiT (D : TKVFModel hT hexp M) (f : M) (x : Fin (n₀ + 1 + m) → M) :
    Fin (n₀ + (m + 1 + 0 + 1)) → M :=
  Fin.append (headPt x) (Fin.snoc (D.lgv (fibPt x) : Fin (m + 1 + 0) → M) f)

/-- The `VF`-coordinate contracted. -/
def lastVF (n₀ m : ℕ) : Fin (n₀ + 1 + m) := Fin.castAdd m (Fin.last n₀)

/-- For an `RV`-pullback, the coordinate is frozen in the slice exactly when it is frozen in the
set. -/
theorem frozen_fib1_iff {X : Set (Fin (n₀ + 1 + m) → M)} (hX : D.IsRVPullback X)
    {x : Fin (n₀ + 1 + m) → M} (hx : x ∈ X) :
    (Fin.castAdd 0 (0 : Fin (m + 1)) : Fin (m + 1 + 0)) ∈
        D.frozen (fib1 X (headPt x)) (D.lgv (fibPt x)) ↔
      lastVF n₀ m ∈ D.frozen X (D.lgv x) := by
  constructor
  · intro h x' hx' hl
    obtain ⟨F, hF⟩ := hX x hx
    have hxF : x ∈ D.rvPolydisc (D.lgv x) F := hF ▸ (⟨hx, rfl⟩ : x ∈ D.lgFiber X (D.lgv x))
    have hx'F : x' ∈ D.rvPolydisc (D.lgv x) F := hF ▸ (⟨hx', hl⟩ : x' ∈ D.lgFiber X (D.lgv x))
    by_contra hne
    -- the point `x` with its last `VF`-coordinate replaced by that of `x'`
    let x'' := Function.update x (lastVF n₀ m) (x' (lastVF n₀ m))
    have hnF : lastVF n₀ m ∉ F := fun hm => hne (hx'F.2 _ hm)
    have hx''F : x'' ∈ D.rvPolydisc (D.lgv x) F := by
      refine ⟨funext fun j => ?_, fun j hj => ?_⟩
      · by_cases hj : j = lastVF n₀ m
        · subst hj; simp only [x'', lgv, Function.update_self]; exact congrFun hl _
        · simp only [x'', lgv, Function.update_of_ne hj]
      · have hj' : j ≠ lastVF n₀ m := fun e => hnF (e ▸ hj)
        simp only [x'', Function.update_of_ne hj']; exact hxF.2 j hj
    have hx'' : x'' ∈ X := (hF ▸ hx''F : x'' ∈ D.lgFiber X (D.lgv x)).1
    have hhead : headPt x'' = headPt x := by
      funext i; simp only [headPt, x'']
      rw [Function.update_of_ne]
      intro e; have := congrArg Fin.val e; simp [lastVF] at this; omega
    have hmem := fibPt_mem hx''
    rw [hhead] at hmem
    have := h (fibPt x'') hmem (by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [fibPt, lgv, Fin.cons_zero]
        have := congrFun hx''F.1 (lastVF n₀ m); simpa [lgv, lastVF] using this
      · simp only [fibPt, lgv, Fin.cons_succ]
        have hne' : Fin.natAdd (n₀ + 1) l ≠ lastVF n₀ m := by
          intro e; have := congrArg Fin.val e; simp [lastVF] at this; omega
        simp only [x'', Function.update_of_ne hne'])
    simp only [fibPt, Fin.cons_zero, x'', lastVF, Function.update_self, lgv] at this
    exact hne this
  · intro h y hy hl
    have := h (Fin.append (Fin.snoc (headPt x) (y 0)) (Fin.tail y)) hy (by
      funext j
      refine Fin.addCases (fun i => ?_) (fun l => ?_) j
      · induction i using Fin.lastCases with
        | last =>
          have := congrFun hl 0
          simpa [lgv, fibPt] using this
        | cast i => simp [lgv, headPt]
      · have := congrFun hl l.succ
        simpa [lgv, fibPt, Fin.tail] using this)
    simpa [lastVF, lgv, fibPt] using this

end TrivialContr

section TrivialContr2

variable {n₀ m : ℕ}

/-- The points at which the contracted coordinate is frozen, resp. not frozen. -/
def partF (D : TKVFModel hT hexp M) (X : Set (Fin (n₀ + 1 + m) → M)) (b : Bool) :
    Set (Fin (n₀ + 1 + m) → M) :=
  {x | x ∈ X ∧ (lastVF n₀ m ∈ D.frozen X (D.lgv x) ↔ b = false)}

theorem satIn_partF (X : Set (Fin (n₀ + 1 + m) → M)) (b : Bool) : D.SatIn (D.partF X b) X :=
  ⟨fun _ h => h.1, fun y hy y' hy' hl => ⟨hy', by rw [hl]; exact hy.2⟩⟩

theorem tkDef_partF {X : Set (Fin (n₀ + 1 + m) → M)} (hX : D.TKDef S X) (b : Bool) :
    D.TKDef S (D.partF X b) := by
  cases b
  · refine (hX.inter (tkDef_mem_frozen' hX (lastVF n₀ m))).congr ?_
    ext x; simp [partF]
  · refine (hX.inter (tkDef_mem_frozen' hX (lastVF n₀ m)).compl).congr ?_
    ext x; simp [partF]

def flagOf (b : Bool) : M := if b then 1 else 0

theorem tkFunV_psiT (hS : TKClosed D S) (b : Bool) :
    D.TKFunV S (D.psiT (n₀ := n₀) (m := m) (flagOf b)) := by
  refine tkFunV_of_coords fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun t => ?_) j
  · simp only [psiT, Fin.append_left, headPt]; exact tkFun1_var _
  · simp only [psiT, Fin.append_right]
    induction t using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, flagOf]
      cases b
      · exact tkFun1_zero'
      · exact tkFun1_one'
    | cast t =>
      simp only [Fin.snoc_castSucc, lgv, fibPt]
      refine Fin.cases ?_ (fun l => ?_) t
      · simp only [Fin.cons_zero]; exact (tkFun1_var _).lg
      · simp only [Fin.cons_succ]; exact (tkFun1_var _).lg

/-- **The contraction by the trivial step.** -/
theorem contr_trivial_eq {X : Set (Fin (n₀ + 1 + m) → M)} (hX : D.IsRVPullback X) :
    D.contr X (g0 n₀ m) (h0 n₀ m) =
      D.psiT (flagOf false) '' D.partF X false ∪ D.psiT (flagOf true) '' D.partF X true := by
  have himg : ∀ a, stepMap (g0 n₀ m) (h0 n₀ m) a '' fib1 X a = fib1 X a := fun a => by
    ext z; simp [stepMap_trivial]
  ext x'
  simp only [contr, cfib, Set.mem_ofPred_eq, himg, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    set a := fun j => x' (Fin.castAdd (m + 1 + 0 + 1) j)
    set x : Fin (n₀ + 1 + m) → M := Fin.append (Fin.snoc a (y 0)) (Fin.tail y)
    have hxX : x ∈ X := hy
    have hhead : headPt x = a := by funext i; simp [x, headPt]
    have hfib : fibPt x = y := by
      rw [← Fin.cons_self_tail y]; funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [x, fibPt, Fin.tail]
    have hx' : x' = Fin.append a (D.cmap0 (fib1 X a) (Fin.castAdd 0 0) y) := by
      rw [he]; exact (Fin.append_castAdd_natAdd).symm
    have hfr := frozen_fib1_iff hX hxX
    rw [hhead, hfib] at hfr
    by_cases hc : lastVF n₀ m ∈ D.frozen X (D.lgv x)
    · left
      refine ⟨x, ⟨hxX, by simp [hc]⟩, ?_⟩
      rw [hx']
      simp only [psiT, hhead, hfib, cmap0, flag0, hfr.mpr hc, if_true, flagOf]
      rfl
    · right
      refine ⟨x, ⟨hxX, by simp [hc]⟩, ?_⟩
      rw [hx']
      simp only [psiT, hhead, hfib, cmap0, flag0, (not_congr hfr).mpr hc, if_false, flagOf]
      rfl
  · rintro (⟨x, ⟨hxX, hb⟩, rfl⟩ | ⟨x, ⟨hxX, hb⟩, rfl⟩)
    · refine ⟨fibPt x, ?_, ?_⟩
      · have := fibPt_mem hxX; simpa [psiT] using this
      · have hc : lastVF n₀ m ∈ D.frozen X (D.lgv x) := by simpa using hb
        have hfr := (frozen_fib1_iff hX hxX).mpr hc
        funext t
        simp only [psiT, Fin.append_right, Fin.append_left]
        show D.cmap0 (fib1 X (headPt x)) (Fin.castAdd 0 0) (fibPt x) t = _
        simp only [cmap0, flag0, hfr, if_true, flagOf]
        rfl
    · refine ⟨fibPt x, ?_, ?_⟩
      · have := fibPt_mem hxX; simpa [psiT] using this
      · have hc : lastVF n₀ m ∉ D.frozen X (D.lgv x) := by simpa using hb
        have hfr : _ ∉ _ := (not_congr (frozen_fib1_iff hX hxX)).mpr hc
        funext t
        simp only [psiT, Fin.append_right, Fin.append_left]
        show D.cmap0 (fib1 X (headPt x)) (Fin.castAdd 0 0) (fibPt x) t = _
        simp only [cmap0, flag0, hfr, if_false, flagOf]
        rfl

end TrivialContr2

section TrivialContr3

variable {n₀ m : ℕ}

theorem flagOf_mem_KΔ (b : Bool) : (flagOf b : M) ∈ D.KΔ := by
  cases b
  · show (0 : M) ∈ D.KΔ; exact D.lg_zero ▸ D.lg_mem_KΔ 0
  · show (1 : M) ∈ D.KΔ; exact D.K_subset_KΔ D.K.one_mem

theorem lg_flagOf (b : Bool) : D.lg (flagOf b : M) = flagOf b := D.lg_of_mem_KΔ (flagOf_mem_KΔ b)

theorem psiT_natAdd_mem_KΔ (b : Bool) (x : Fin (n₀ + 1 + m) → M) (t : Fin (m + 1 + 0 + 1)) :
    D.psiT (flagOf b) x (Fin.natAdd n₀ t) ∈ D.KΔ := by
  simp only [psiT, Fin.append_right]
  induction t using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact flagOf_mem_KΔ b
  | cast t => simp only [Fin.snoc_castSucc, lgv]; exact D.lg_mem_KΔ _

theorem lgv_psiT (b : Bool) (x : Fin (n₀ + 1 + m) → M) :
    D.lgv (D.psiT (flagOf b) x) = Fin.append (fun i => D.lg (x (Fin.castAdd m i.castSucc)))
      (Fin.snoc (D.lgv (fibPt x) : Fin (m + 1 + 0) → M) (flagOf b)) := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun t => ?_) q
  · simp [psiT, lgv, headPt]
  · simp only [psiT, lgv, Fin.append_right]
    induction t using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact lg_flagOf b
    | cast t => simp only [Fin.snoc_castSucc]; exact D.lg_lg _

theorem lgv_psiT_iff {X : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) (b : Bool)
    {x x' : Fin (n₀ + 1 + m) → M} (hx : x ∈ X) (hx' : x' ∈ X) :
    D.lgv (D.psiT (flagOf b) x) = D.lgv (D.psiT (flagOf b) x') ↔ D.lgv x = D.lgv x' := by
  rw [lgv_psiT, lgv_psiT]
  constructor
  · intro h
    have h1 : ∀ i : Fin n₀, D.lg (x (Fin.castAdd m i.castSucc)) =
        D.lg (x' (Fin.castAdd m i.castSucc)) := fun i => by
      have := congrFun h (Fin.castAdd _ i); simpa using this
    have h2 : D.lgv (fibPt x) = D.lgv (fibPt x') := by
      funext j
      have := congrFun h (Fin.natAdd n₀ (Fin.castSucc j)); simpa using this
    funext q
    refine Fin.addCases (fun i => ?_) (fun l => ?_) q
    · induction i using Fin.lastCases with
      | last => have := congrFun h2 0; simpa [lgv, fibPt] using this
      | cast i => exact h1 i
    · have := congrFun h2 l.succ; simpa [lgv, fibPt] using this
  · intro h
    have h1 : (fun i : Fin n₀ => D.lg (x (Fin.castAdd m i.castSucc))) =
        fun i : Fin n₀ => D.lg (x' (Fin.castAdd m i.castSucc)) := by
      funext i; exact congrFun h _
    have h2 : D.lgv (fibPt x) = D.lgv (fibPt x') := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [lgv, fibPt, Fin.cons_zero]; exact congrFun h _
      · simp only [lgv, fibPt, Fin.cons_succ]; exact congrFun h _
    rw [h1, h2]

theorem deg_castAddEmb_zero {k : ℕ} (G : Finset (Fin k)) (w : Fin (k + 0) → M) :
    deg (G.map (Fin.castAddEmb 0)) w = deg G (fun l => w (Fin.castAdd 0 l)) := by
  unfold deg; rw [Finset.filter_map, Finset.card_map]; congr 1

theorem deg_psiT {X : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) {Fl : Finset (Fin m)}
    (b : Bool) {x : Fin (n₀ + 1 + m) → M} (hx : x ∈ X) :
    deg ((newFl Fl 0).map (Fin.natAddEmb n₀)) (D.psiT (flagOf b) x) =
      deg (Fl.map (Fin.natAddEmb (n₀ + 1))) x + if b then 1 else 0 := by
  classical
  have hxK : ∀ l, x (Fin.natAdd (n₀ + 1) l) ∈ D.KΔ := fun l =>
    hK (fun i => x (Fin.castAdd m i)) (fun l => x (Fin.natAdd (n₀ + 1) l))
      (by show Fin.append _ _ ∈ X; rw [Fin.append_castAdd_natAdd]; exact hx) l
  rw [show D.psiT (flagOf b) x = Fin.append (headPt x)
    (Fin.snoc (D.lgv (fibPt x)) (flagOf b) : Fin (m + 1 + 0 + 1) → M) from rfl, deg_natAdd,
    newFl, show insert (Fin.last (m + 1 + 0)) ((Fl.map (Fin.succEmb m)).map
      ((Fin.castAddEmb 0).trans Fin.castSuccEmb)) =
      insert (Fin.last (m + 1 + 0)) (((Fl.map (Fin.succEmb m)).map (Fin.castAddEmb 0)).map
        Fin.castSuccEmb) by simp [Finset.map_map]; rfl,
    deg_snoc, deg_castAddEmb_zero]
  have e1 : deg (Fl.map (Fin.succEmb m)) (fun l => D.lgv (fibPt x) (Fin.castAdd 0 l)) =
      deg Fl (fun l => x (Fin.natAdd (n₀ + 1) l)) := by
    unfold deg; rw [Finset.filter_map, Finset.card_map]; congr 1
    refine Finset.filter_congr fun l _ => ?_
    simp [lgv, fibPt, D.lg_of_mem_KΔ (hxK l)]
  have e2 : deg (Fl.map (Fin.natAddEmb (n₀ + 1))) x = deg Fl (fun l => x (Fin.natAdd (n₀ + 1) l)) := by
    unfold deg; rw [Finset.filter_map, Finset.card_map]; congr 1
  rw [e1, e2]
  cases b <;> simp [flagOf]

end TrivialContr3

section TrivialContr4

variable {n₀ m : ℕ}

theorem tail_mem_KΔ {X : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) {x : Fin (n₀ + 1 + m) → M}
    (hx : x ∈ X) (l : Fin m) : x (Fin.natAdd (n₀ + 1) l) ∈ D.KΔ :=
  hK (fun i => x (Fin.castAdd m i)) (fun l => x (Fin.natAdd (n₀ + 1) l))
    (by show Fin.append _ _ ∈ X; rw [Fin.append_castAdd_natAdd]; exact hx) l

/-- **The frozen counts under the trivial contraction.** On a part `P` of `partF X b` that is a
union of polydiscs of `X`, the contracted coordinate counts once more before contraction when it is
not frozen (`b = true`). -/
theorem card_frozenFS_psiT {X P : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) (hP : D.SatIn P X)
    {b : Bool} (hPb : P ⊆ D.partF X b) {x : Fin (n₀ + 1 + m) → M} (hx : x ∈ P) :
    (frozenFS D (D.psiT (flagOf b) '' P) (D.psiT (flagOf b) x))ᶜ.card + (if b then 1 else 0) =
      (frozenFS D P x)ᶜ.card := by
  classical
  have hxX := hP.1 hx
  have hfrP : D.frozen P (D.lgv x) = D.frozen X (D.lgv x) := frozen_of_satIn hP hx
  set I := Finset.univ.filter fun i : Fin n₀ => Fin.castAdd m i.castSucc ∉ D.frozen P (D.lgv x)
  -- the frozen coordinates of the contracted part
  have hA : ∀ i : Fin n₀, (Fin.castAdd (m + 1 + 0 + 1) i ∈
      D.frozen (D.psiT (flagOf b) '' P) (D.lgv (D.psiT (flagOf b) x)) ↔
        Fin.castAdd m i.castSucc ∈ D.frozen P (D.lgv x)) := by
    intro i
    constructor
    · intro h x' hx' hl
      have := h (D.psiT (flagOf b) x') ⟨x', hx', rfl⟩
        ((lgv_psiT_iff hK b (hP.1 hx') hxX).mpr hl)
      simpa [psiT, headPt, lgv] using this
    · rintro h _ ⟨x', hx', rfl⟩ hl
      have hl' := (lgv_psiT_iff hK b (hP.1 hx') hxX).mp hl
      have := h x' hx' hl'
      simpa [psiT, headPt, lgv] using this
  have hB : ∀ t : Fin (m + 1 + 0 + 1), Fin.natAdd n₀ t ∈
      D.frozen (D.psiT (flagOf b) '' P) (D.lgv (D.psiT (flagOf b) x)) := by
    rintro t _ ⟨x', hx', rfl⟩ hl
    have := congrFun hl (Fin.natAdd n₀ t)
    simp only [lgv] at this ⊢
    rwa [D.lg_of_mem_KΔ (psiT_natAdd_mem_KΔ b x' t)] at this
  have hC : ∀ l : Fin m, Fin.natAdd (n₀ + 1) l ∈ D.frozen P (D.lgv x) := by
    intro l x' hx' hl
    have := congrFun hl (Fin.natAdd (n₀ + 1) l)
    simp only [lgv] at this ⊢
    rwa [D.lg_of_mem_KΔ (tail_mem_KΔ hK (hP.1 hx') l)] at this
  have hD : lastVF n₀ m ∉ D.frozen P (D.lgv x) ↔ b = true := by
    rw [hfrP]
    have := (hPb hx).2
    cases b <;> simp_all
  have hC' : (frozenFS D (D.psiT (flagOf b) '' P) (D.psiT (flagOf b) x))ᶜ =
      I.map (Fin.castAddEmb (m + 1 + 0 + 1)) := by
    ext j
    simp only [Finset.mem_compl, mem_frozenFS, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Fin.castAddEmb_apply, I]
    refine Fin.addCases (fun i => ?_) (fun t => ?_) j
    · rw [hA i]
      constructor
      · intro h; exact ⟨i, h, rfl⟩
      · rintro ⟨i', hi', e⟩
        rw [Fin.castAdd_injective _ _ e] at hi'; exact hi'
    · simp only [hB t, not_true_eq_false, false_iff, not_exists, not_and]
      intro i _ e
      have := congrArg Fin.val e; simp at this; omega
  have hCc : (frozenFS D P x)ᶜ = I.map (Fin.castSuccEmb.trans (Fin.castAddEmb m)) ∪
      (if b then {lastVF n₀ m} else ∅) := by
    ext j
    simp only [Finset.mem_compl, mem_frozenFS, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Fin.castSuccEmb_apply, Fin.castAddEmb_apply, I]
    refine Fin.addCases (fun i => ?_) (fun l => ?_) j
    · induction i using Fin.lastCases with
      | last =>
        rw [show Fin.castAdd m (Fin.last n₀) = lastVF n₀ m from rfl, hD]
        constructor
        · intro hb; right; simp [hb]
        · rintro (⟨i', -, e⟩ | h)
          · have := congrArg Fin.val e; simp [lastVF] at this; omega
          · cases b <;> simp_all
      | cast i =>
        constructor
        · intro h; left; exact ⟨i, h, rfl⟩
        · rintro (⟨i', hi', e⟩ | h)
          · rw [show i' = i from Fin.castSucc_injective _ (Fin.castAdd_injective _ _ e)] at hi'
            exact hi'
          · split_ifs at h
            · rw [Finset.mem_singleton] at h
              have := congrArg Fin.val h; simp [lastVF] at this; omega
            · simp at h
    · simp only [hC l, not_true_eq_false, false_iff, not_or, not_exists, not_and]
      refine ⟨fun i _ e => ?_, ?_⟩
      · have := congrArg Fin.val e; simp at this; omega
      · split_ifs
        · rw [Finset.mem_singleton]; intro e
          have := congrArg Fin.val e; simp [lastVF] at this; omega
        · simp
  rw [hC', hCc, Finset.card_map]
  have hdisj : Disjoint (I.map (Fin.castSuccEmb.trans (Fin.castAddEmb m)))
      (if b then {lastVF n₀ m} else ∅) := by
    split_ifs
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_map, Function.Embedding.trans_apply, Fin.castSuccEmb_apply,
        Fin.castAddEmb_apply, not_exists, not_and]
      intro i _ e; have := congrArg Fin.val e; simp [lastVF] at this; omega
    · exact Finset.disjoint_empty_right _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  cases b <;> simp

/-- **The trivially contracted set is an `RV`-pullback.** -/
theorem isRVPullback_contr_trivial {X : Set (Fin (n₀ + 1 + m) → M)} (hX : D.IsRVPullback X)
    (hK : D.KTail X) : D.IsRVPullback (D.contr X (g0 n₀ m) (h0 n₀ m)) := by
  rw [contr_trivial_eq hX]
  have key : ∀ b : Bool, ∀ x ∈ D.partF X b, ∃ F : Set (Fin (n₀ + (m + 1 + 0 + 1))),
      D.lgFiber (D.psiT (flagOf false) '' D.partF X false ∪
        D.psiT (flagOf true) '' D.partF X true) (D.lgv (D.psiT (flagOf b) x)) =
        D.rvPolydisc (D.lgv (D.psiT (flagOf b) x)) F := by
    intro b x hxb
    have hxX := hxb.1
    obtain ⟨F, hF⟩ := hX x hxX
    have hxF : x ∈ D.rvPolydisc (D.lgv x) F := hF ▸ (⟨hxX, rfl⟩ : x ∈ D.lgFiber X (D.lgv x))
    refine ⟨(Fin.castAdd _) '' {i : Fin n₀ | Fin.castAdd m i.castSucc ∈ F} ∪
      Set.range (Fin.natAdd n₀), ?_⟩
    -- the flag determines the part
    have hpart : ∀ (b' : Bool) (x' : Fin (n₀ + 1 + m) → M), x' ∈ D.partF X b' →
        D.lgv (D.psiT (flagOf b') x') = D.lgv (D.psiT (flagOf b) x) → b' = b ∧ D.lgv x' = D.lgv x := by
      intro b' x' hx' hl
      have hfl : (flagOf b' : M) = flagOf b := by
        have hl2 := hl
        rw [lgv_psiT, lgv_psiT] at hl2
        have := congrFun hl2 (Fin.natAdd n₀ (Fin.last (m + 1 + 0)))
        rw [Fin.append_right, Fin.append_right, Fin.snoc_last, Fin.snoc_last] at this
        exact this
      have hbb : b' = b := by cases b <;> cases b' <;> simp_all [flagOf]
      subst hbb
      exact ⟨rfl, (lgv_psiT_iff hK b' hx'.1 hxX).mp hl⟩
    ext z
    constructor
    · rintro ⟨hz, hl⟩
      obtain ⟨b', x', hx', rfl⟩ : ∃ b' x', x' ∈ D.partF X b' ∧ D.psiT (flagOf b') x' = z := by
        rcases hz with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
        · exact ⟨false, x', hx', rfl⟩
        · exact ⟨true, x', hx', rfl⟩
      obtain ⟨rfl, hl'⟩ := hpart b' x' hx' hl
      have hx'F : x' ∈ D.rvPolydisc (D.lgv x) F :=
        hF ▸ (⟨hx'.1, hl'⟩ : x' ∈ D.lgFiber X (D.lgv x))
      refine ⟨hl, fun j hj => ?_⟩
      rcases hj with ⟨i, hi, rfl⟩ | ⟨t, rfl⟩
      · have := hx'F.2 _ hi
        rw [lgv_psiT]
        simp only [psiT, headPt, Fin.append_left]
        rw [this]; rfl
      · have := congrFun hl (Fin.natAdd n₀ t)
        simp only [lgv] at this ⊢
        rw [← this, D.lg_of_mem_KΔ (psiT_natAdd_mem_KΔ b' x' t)]
    · rintro ⟨hl, hfr⟩
      -- the point of `X` with the first coordinates of `z`
      let x'' : Fin (n₀ + 1 + m) → M := Fin.append
        (Fin.snoc (fun i => z (Fin.castAdd _ i)) (x (lastVF n₀ m)))
        (fun l => x (Fin.natAdd (n₀ + 1) l))
      have hx''F : x'' ∈ D.rvPolydisc (D.lgv x) F := by
        refine ⟨funext fun q => ?_, fun q hq => ?_⟩
        · refine Fin.addCases (fun i => ?_) (fun l => ?_) q
          · induction i using Fin.lastCases with
            | last => simp [x'', lgv, lastVF]
            | cast i =>
              have := congrFun hl (Fin.castAdd _ i)
              rw [lgv_psiT] at this
              simpa [x'', lgv] using this
          · simp [x'', lgv]
        · refine Fin.addCases (fun i => ?_) (fun l => ?_) q hq
          · induction i using Fin.lastCases with
            | last => intro h; have := hxF.2 _ h; simpa [x'', lastVF] using this
            | cast i =>
              intro h
              have := hfr (Fin.castAdd _ i) (Or.inl ⟨i, h, rfl⟩)
              rw [lgv_psiT] at this
              simpa [x'', lgv] using this
          · intro h; have := hxF.2 _ h; simpa [x''] using this
      have hx'' : x'' ∈ X := (hF ▸ hx''F : x'' ∈ D.lgFiber X (D.lgv x)).1
      have hx''b : x'' ∈ D.partF X b := ⟨hx'', by rw [hx''F.1]; exact hxb.2⟩
      have hz : D.psiT (flagOf b) x'' = z := by
        funext q
        refine Fin.addCases (fun i => ?_) (fun t => ?_) q
        · simp [psiT, headPt, x'']
        · have := hfr (Fin.natAdd n₀ t) (Or.inr ⟨t, rfl⟩)
          rw [this, lgv_psiT, Fin.append_right]
          have hfib : fibPt x'' = fibPt x := by
            funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp [fibPt, x'', lastVF]
          simp only [psiT, Fin.append_right, hfib]
      refine ⟨?_, hl⟩
      rw [← hz]
      cases b
      · exact Or.inl ⟨x'', hx''b, rfl⟩
      · exact Or.inr ⟨x'', hx''b, rfl⟩
  rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact key false x hx
  · exact key true x hx

end TrivialContr4

section TrivialContr5

variable {n₀ m : ℕ}

theorem deg_tail_eq_of_lgv {X : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) {Fl : Finset (Fin m)}
    {x x' : Fin (n₀ + 1 + m) → M} (hx : x ∈ X) (hx' : x' ∈ X) (hl : D.lgv x' = D.lgv x) :
    deg (Fl.map (Fin.natAddEmb (n₀ + 1))) x' = deg (Fl.map (Fin.natAddEmb (n₀ + 1))) x := by
  refine deg_congr fun l hl' => ?_
  simp only [Finset.mem_map, Fin.natAddEmb_apply] at hl'
  obtain ⟨l, -, rfl⟩ := hl'
  have := congrFun hl (Fin.natAdd (n₀ + 1) l)
  simp only [lgv] at this
  rwa [D.lg_of_mem_KΔ (tail_mem_KΔ hK hx' l), D.lg_of_mem_KΔ (tail_mem_KΔ hK hx l)] at this

theorem satIn_gpart_partF {X : Set (Fin (n₀ + 1 + m) → M)} (hK : D.KTail X) (Fl : Finset (Fin m))
    (b : Bool) (d : ℕ) :
    D.SatIn (gpart (Fl.map (Fin.natAddEmb (n₀ + 1))) (D.partF X b) d) X := by
  refine ⟨fun _ h => h.1.1, fun y hy y' hy' hl => ⟨(satIn_partF X b).2 y hy.1 y' hy' hl, ?_⟩⟩
  rw [deg_tail_eq_of_lgv hK hy.1.1 hy' hl]; exact hy.2

/-- **The trivial contraction keeps the class.** -/
theorem Hyp4K.τG_contr_trivial (H : D.Hyp4K S) {X : Set (Fin (n₀ + 1 + m) → M)}
    (hX : D.TKDef S X) (hK : D.KTail X) (hpb : D.IsRVPullback X) (Fl : Finset (Fin m)) :
    τG H.vdd ((newFl Fl 0).map (Fin.natAddEmb n₀)) (D.contr X (g0 n₀ m) (h0 n₀ m)) =
      τG H.vdd (Fl.map (Fin.natAddEmb (n₀ + 1))) X := by
  classical
  have hS := H.closed
  set Fl1 := Fl.map (Fin.natAddEmb (n₀ + 1))
  set Flc := (newFl Fl 0).map (Fin.natAddEmb n₀)
  set P : Bool → ℕ → Set (Fin (n₀ + 1 + m) → M) := fun b d => gpart Fl1 (D.partF X b) d
  have hPdef : ∀ b d, D.TKDef S (P b d) := fun b d => tkDef_gpart (tkDef_partF hX b) d
  have hPsat : ∀ b d, D.SatIn (P b d) X := fun b d => satIn_gpart_partF hK Fl b d
  have hPsub : ∀ b d, P b d ⊆ D.partF X b := fun b d _ h => h.1
  have hQdef : ∀ b d, D.TKDef S (D.psiT (flagOf b) '' P b d) := fun b d =>
    tkDef_image (hPdef b d) (tkFunV_psiT hS b)
  -- the shifts
  have hshift : ∀ b d, gclsR H.vdd (P b d) =
      Polynomial.X ^ (if b then 1 else 0) * gclsR H.vdd (D.psiT (flagOf b) '' P b d) := by
    intro b d
    refine H.gclsR_eq_of_span_shift (hPdef b d) (hPdef b d) (hQdef b d) (tkFunV_comp_map id)
      (tkFunV_psiT hS b) (Set.image_id _) rfl
      (fun x hx x' hx' => (lgv_psiT_iff hK b ((hPsat b d).1 hx) ((hPsat b d).1 hx')).symm)
      _ fun x hx => card_frozenFS_psiT hK (hPsat b d) (hPsub b d) hx
  -- the degree parts of the contracted set
  have hC : D.contr X (g0 n₀ m) (h0 n₀ m) =
      D.psiT (flagOf false) '' D.partF X false ∪ D.psiT (flagOf true) '' D.partF X true :=
    contr_trivial_eq hpb
  have hdeg : ∀ b, ∀ x ∈ X, deg Flc (D.psiT (flagOf b) x) = deg Fl1 x + if b then 1 else 0 :=
    fun b x hx => deg_psiT hK b hx
  have hpartC0 : gpart Flc (D.contr X (g0 n₀ m) (h0 n₀ m)) 0 = D.psiT (flagOf false) '' P false 0 := by
    rw [hC]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hd⟩
      · rw [hdeg false x hx.1] at hd; exact ⟨x, ⟨hx, by simpa using hd⟩, rfl⟩
      · rw [hdeg true x hx.1] at hd; simp at hd
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      exact ⟨Or.inl ⟨x, hx, rfl⟩, by rw [hdeg false x hx.1]; simpa using hd⟩
  have hpartCS : ∀ e, gpart Flc (D.contr X (g0 n₀ m) (h0 n₀ m)) (e + 1) =
      D.psiT (flagOf false) '' P false (e + 1) ∪ D.psiT (flagOf true) '' P true e := by
    intro e
    rw [hC]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hd⟩
      · rw [hdeg false x hx.1] at hd; exact Or.inl ⟨x, ⟨hx, by simpa using hd⟩, rfl⟩
      · rw [hdeg true x hx.1] at hd; exact Or.inr ⟨x, ⟨hx, by simpa using hd⟩, rfl⟩
    · rintro (⟨x, ⟨hx, hd⟩, rfl⟩ | ⟨x, ⟨hx, hd⟩, rfl⟩)
      · exact ⟨Or.inl ⟨x, hx, rfl⟩, by rw [hdeg false x hx.1]; simpa using hd⟩
      · exact ⟨Or.inr ⟨x, hx, rfl⟩, by rw [hdeg true x hx.1]; simp [hd]⟩
  -- the parts of the contracted set are unions of polydiscs
  have hsatQ : ∀ b d e, (∀ x ∈ P b d, deg Flc (D.psiT (flagOf b) x) = e) →
      D.SatIn (D.psiT (flagOf b) '' P b d) (gpart Flc (D.contr X (g0 n₀ m) (h0 n₀ m)) e) := by
    intro b d e hde
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, hde x hx⟩
      rw [hC]
      cases b
      · exact Or.inl ⟨x, hPsub false d hx, rfl⟩
      · exact Or.inr ⟨x, hPsub true d hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ z' ⟨hz', -⟩ hl
      rw [hC] at hz'
      obtain ⟨b', x', hx', rfl⟩ : ∃ b' x', x' ∈ D.partF X b' ∧ D.psiT (flagOf b') x' = z' := by
        rcases hz' with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
        · exact ⟨false, x', hx', rfl⟩
        · exact ⟨true, x', hx', rfl⟩
      have hfl : (flagOf b' : M) = flagOf b := by
        have hl2 := hl
        rw [lgv_psiT, lgv_psiT] at hl2
        have := congrFun hl2 (Fin.natAdd n₀ (Fin.last (m + 1 + 0)))
        rw [Fin.append_right, Fin.append_right, Fin.snoc_last, Fin.snoc_last] at this
        exact this
      have hbb : b' = b := by cases b <;> cases b' <;> simp_all [flagOf]
      subst hbb
      have hl' := (lgv_psiT_iff hK b' hx'.1 ((hPsat b' d).1 hx)).mp hl
      exact ⟨x', (hPsat b' d).2 x hx x' hx'.1 hl', rfl⟩
  have hgC0 : gclsR H.vdd (gpart Flc (D.contr X (g0 n₀ m) (h0 n₀ m)) 0) =
      gclsR H.vdd (P false 0) := by
    rw [hpartC0, hshift false 0]; simp
  have hCdef : D.TKDef S (D.contr X (g0 n₀ m) (h0 n₀ m)) :=
    tkDef_contr hX (isStep_trivial hX hpb)
  have hdisjC : ∀ d d', Disjoint (D.psiT (flagOf false) '' P false d)
      (D.psiT (flagOf true) '' P true d') := by
    intro d d'
    rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨x', -, e⟩
    have := congrFun e (Fin.natAdd n₀ (Fin.last (m + 1 + 0)))
    simp only [psiT, Fin.append_right, Fin.snoc_last, flagOf] at this
    simp at this
  have hgCS : ∀ e, gclsR H.vdd (gpart Flc (D.contr X (g0 n₀ m) (h0 n₀ m)) (e + 1)) =
      gclsR H.vdd (P false (e + 1)) + gclsR H.vdd (D.psiT (flagOf true) '' P true e) := by
    intro e
    have h0' := hshift false (e + 1)
    simp only [Bool.false_eq_true, if_false, pow_zero, one_mul] at h0'
    rw [H.gclsR_union_of_sat (tkDef_gpart hCdef _) (hQdef false (e + 1)) (hQdef true e)
      (hsatQ false (e + 1) (e + 1) fun x hx => by rw [hdeg false x (hPsub _ _ hx).1]; simpa using hx.2)
      (hsatQ true e (e + 1) fun x hx => by rw [hdeg true x (hPsub _ _ hx).1]; simp [hx.2])
      (hpartCS e) (hdisjC _ _), h0']
  have hgX : ∀ d, gclsR H.vdd (gpart Fl1 X d) = gclsR H.vdd (P false d) + gclsR H.vdd (P true d) := by
    intro d
    refine H.gclsR_union_of_sat (tkDef_gpart hX d) (hPdef false d) (hPdef true d) ?_ ?_ ?_ ?_
    · refine ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun y hy y' hy' hl => ?_⟩
      exact ((hPsat false d).2 y hy y' hy'.1 hl)
    · refine ⟨fun x hx => ⟨hx.1.1, hx.2⟩, fun y hy y' hy' hl => ?_⟩
      exact ((hPsat true d).2 y hy y' hy'.1 hl)
    · ext x
      simp only [P, gpart, partF, Set.mem_union, Set.mem_ofPred_eq]
      by_cases h : lastVF n₀ m ∈ D.frozen X (D.lgv x) <;> simp [h]
    · rw [Set.disjoint_left]
      rintro x ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩
      simp_all
  have hempty : ∀ b, P b (n₀ + m + 2) = ∅ := fun b => by
    ext x
    simp only [P, gpart, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h
    have : deg Fl1 x ≤ m := by
      unfold deg
      calc (Fl1.filter fun l => x l = 1).card ≤ Fl1.card := Finset.card_filter_le _ _
        _ = Fl.card := Finset.card_map _
        _ ≤ m := by simpa using Finset.card_le_univ Fl
    omega
  -- assembling
  rw [τG_eq_sum H (by omega : n₀ + (m + 1 + 0 + 1) ≤ n₀ + m + 2) Flc _,
    τG_eq_sum H (by omega : n₀ + 1 + m ≤ n₀ + m + 2) Fl1 X]
  simp only [← map_pow, ← map_mul, ← map_sum]
  congr 1
  rw [Finset.sum_range_succ' _ (n₀ + m + 2)]
  simp only [hgCS, hgC0, hgX, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (fun d => Polynomial.X ^ d * gclsR H.vdd (P false d)) (n₀ + m + 2),
    Finset.sum_range_succ (fun d => Polynomial.X ^ d * gclsR H.vdd (P true d)) (n₀ + m + 2), hempty true,
    gclsR_empty H]
  have hT : ∀ e ∈ Finset.range (n₀ + m + 2), Polynomial.X ^ (e + 1) * gclsR H.vdd
      (D.psiT (flagOf true) '' P true e) = Polynomial.X ^ e * gclsR H.vdd (P true e) := fun e _ => by
    rw [hshift true e]; simp only [if_true, pow_one]; ring
  have hB := Finset.sum_congr rfl hT
  simp only [hB, add_zero, pow_zero, one_mul]
  ring

/-- **An `RV`-pullback has a standard contraction with the class `τG` of the set.** -/
theorem Hyp4X.contrVal_of_isRVPullback (H : D.Hyp4X S) : ∀ (n : ℕ) {m : ℕ}
    (Fl : Finset (Fin m)) {X : Set (Fin (n + m) → M)}, D.TKDef S X → D.KTail X →
    D.IsRVPullback X → ContrVal S H.vdd n m Fl X (τG H.vdd (Fl.map (Fin.natAddEmb n)) X)
  | 0, m, Fl, X, hX, hK, _ => by
    have hval : τG H.vdd Fl (fib0 X) = τG H.vdd (Fl.map (Fin.natAddEmb 0)) X := by
      have hXK : ∀ z ∈ X, ∀ j, z j ∈ D.KΔ := fun z hz j => by
        have := hK Fin.elim0 (fun l => z (Fin.natAdd 0 l))
          (by show Fin.append _ _ ∈ X; convert hz using 1; funext q
              refine Fin.addCases (fun i => i.elim0) (fun l => ?_) q; simp) (j.cast (by omega))
        convert this using 2; ext; simp
      have e1 := H.toHyp4K.τG_relabel_KΔ (finCongr (Nat.zero_add m)) (Fl := Fl.map (Fin.natAddEmb 0))
        hX hXK
      rw [← e1]
      congr 1
      · ext j
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.natAddEmb_apply, finCongr_apply]
        constructor
        · intro h; exact ⟨Fin.natAdd 0 j, ⟨j, h, rfl⟩, Fin.ext (by simp)⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, e⟩
          rwa [show a = j from Fin.ext (by simpa using congrArg Fin.val e)] at ha
      · ext c
        simp only [fib0, vfib, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · intro hc
          refine ⟨c ∘ finCongr (Nat.zero_add m), ?_, by funext j; simp⟩
          convert hc using 1; funext q
          refine Fin.addCases (fun i => i.elim0) (fun l => ?_) q; simp
        · rintro ⟨z, hz, rfl⟩
          convert hz using 1; funext q
          refine Fin.addCases (fun i => i.elim0) (fun l => ?_) q; simp
    rw [← hval]
    exact ContrVal.nil Fl X
  | n₀ + 1, m, Fl, X, hX, hK, hpb => by
    have hstep := isStep_trivial hX hpb
    have := H.contrVal_of_isRVPullback n₀ (newFl Fl 0) (tkDef_contr hX hstep)
      (kTail_contr X _ _) (isRVPullback_contr_trivial hpb hK)
    rw [H.τG_contr_trivial hX hK hpb Fl] at this
    exact ContrVal.cons hstep this

end TrivialContr5

end TKVFModel

end PseudoExp.Section2
