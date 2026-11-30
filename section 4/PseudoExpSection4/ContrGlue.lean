module

public import PseudoExpSection4.ContrBase
public import PseudoExpSection4.TagAdd

/-!
# Gluing standard contractions along `KΔ`-coordinates

For `Y ⊆ VF^k × KΔ^q` and positions `J : Fin l → Fin q` of `KΔ`-coordinates:

* `frontJ J Y ⊆ VF^{l+k} × KΔ^q`: the points of `Y` with the coordinates at `J` copied in front,
  as `VF`-coordinates. `Hyp4X.contrVal_frontJ`: a standard contraction of `Y` gives one of
  `frontJ J Y` with the same class (each step is carried along; the copied coordinates are in
  `KΔ`, so their contraction does not change the class).
* `sliceJ J Y d`: the points of `Y` whose coordinates at `J` are `d`; it is the fiber of
  `frontJ J Y` over `d` (`fibK_frontJ`).
* `Hyp4X.glue_slices`: **gluing over a `KΔ`-valued map**: if, for every `d`, the slices of `Y` and
  `Y'` over `d` have standard contractions (over `𝕊⟨d⟩`) with the same class, so have `Y` and
  `Y'`.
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

/-! ### Sets in `KΔ` -/

/-- A set all of whose coordinates lie in `KΔ` is an `RV`-pullback (each point is its own
polydisc). -/
theorem isRVPullback_of_allKΔ {N : ℕ} {X : Set (Fin N → M)} (hX : ∀ z ∈ X, ∀ j, z j ∈ D.KΔ) :
    D.IsRVPullback X := by
  intro x hx
  refine ⟨Set.univ, ?_⟩
  have hlx : D.lgv x = x := _root_.funext fun j => D.lg_of_mem_KΔ (hX x hx j)
  ext y
  constructor
  · rintro ⟨hy, hly⟩
    have hly' : D.lgv y = y := _root_.funext fun j => D.lg_of_mem_KΔ (hX y hy j)
    exact ⟨hly, fun i _ => by rw [← hly', hly]⟩
  · rintro ⟨hly, hyi⟩
    have : y = x := by
      rw [← hlx]; exact _root_.funext fun i => hyi i (Set.mem_univ i)
    subst this
    exact ⟨hx, hly⟩

/-- The class `τ` of a set in `KΔ` is invariant under definable bijections that keep the
degree. -/
theorem Hyp4K.τG_eq_of_bijOn_KΔ (H : D.Hyp4K S) {N N' : ℕ} {Fl : Finset (Fin N)}
    {Fl' : Finset (Fin N')} {X : Set (Fin N → M)} {Y : Set (Fin N' → M)} (hX : D.TKDef S X)
    (hXK : ∀ z ∈ X, ∀ j, z j ∈ D.KΔ) (hYK : ∀ z ∈ Y, ∀ j, z j ∈ D.KΔ)
    {f : (Fin N → M) → (Fin N' → M)} (hf : D.TKFunV S f) (hb : Set.BijOn f X Y)
    (hdeg : ∀ x ∈ X, deg Fl' (f x) = deg Fl x) : τG H.vdd Fl X = τG H.vdd Fl' Y := by
  have hS := H.closed
  rw [τG_KΔ H (le_max_left N N') hXK, τG_KΔ H (le_max_right N N') hYK]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 2
  have hpart : gpart Fl' Y d = f '' gpart Fl X d := by
    ext y
    constructor
    · rintro ⟨hy, hd⟩
      obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
      exact ⟨x, ⟨hx, by rw [← hdeg x hx]; exact hd⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
      exact ⟨hb.mapsTo hx, by rw [hdeg x hx]; exact hd⟩
  rw [hpart, Set.image_image]
  exact (H.cls_image_eq (tkDef_gpart hX d) (tkFunV_codeF hS _)
    (hf.comp (tkFunV_codeF hS _)) (fun _ _ j => codeF_mem_K _ _ j)
    (fun _ _ j => codeF_mem_K _ _ j)
    fun z hz z' hz' => by
      constructor
      · intro e; rw [codeF_univ_inj_KΔ (hXK z hz.1) (hXK z' hz'.1) e]
      · intro e
        have := codeF_univ_inj_KΔ (hYK _ (hb.mapsTo hz.1)) (hYK _ (hb.mapsTo hz'.1)) e
        rw [hb.injOn hz.1 hz'.1 this])

/-! ### Slices along several `KΔ`-coordinates -/

/-- The points of `X` whose coordinates at `P` are `v`. -/
def cslV {K l : ℕ} (X : Set (Fin K → M)) (P : Fin l → Fin K) (v : Fin l → M) :
    Set (Fin K → M) :=
  {w | w ∈ X ∧ ∀ i, w (P i) = v i}

theorem satIn_cslV {K l : ℕ} {X : Set (Fin K → M)} {P : Fin l → Fin K}
    (hP : ∀ w ∈ X, ∀ i, w (P i) ∈ D.KΔ) (v : Fin l → M) : D.SatIn (cslV X P v) X := by
  refine ⟨fun w hw => hw.1, fun y hy y' hy' hl => ⟨hy', fun i => ?_⟩⟩
  have e := congrFun hl (P i)
  simp only [lgv] at e
  rw [D.lg_of_mem_KΔ (hP y' hy' i), D.lg_of_mem_KΔ (hP y hy.1 i)] at e
  rw [e]; exact hy.2 i

/-! ### Copying `KΔ`-coordinates in front -/

section Front

variable {l k q : ℕ}

/-- The last `k + q` coordinates. -/
def restF (z : Fin (l + k + q) → M) : Fin (k + q) → M :=
  Fin.append (fun i => z (Fin.castAdd q (Fin.natAdd l i))) fun j => z (Fin.natAdd (l + k) j)

/-- `Y` with its coordinates at `J` copied in front, as `VF`-coordinates. -/
def frontJ (J : Fin l → Fin q) (Y : Set (Fin (k + q) → M)) : Set (Fin (l + k + q) → M) :=
  {z | restF z ∈ Y ∧ ∀ i, z (Fin.castAdd q (Fin.castAdd k i)) = z (Fin.natAdd (l + k) (J i))}

/-- The points of `Y` whose coordinates at `J` are `d`. -/
def sliceJ (J : Fin l → Fin q) (Y : Set (Fin (k + q) → M)) (d : Fin l → M) :
    Set (Fin (k + q) → M) :=
  {y | y ∈ Y ∧ ∀ i, y (Fin.natAdd k (J i)) = d i}

theorem restF_insK (d : Fin l → M) (w : Fin (k + q) → M) : restF (insK d w) = w := by
  funext z
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [restF, insK, Fin.append_left, Fin.append_right]
  · simp only [restF, insK, Fin.append_right]

theorem fibK_frontJ (J : Fin l → Fin q) (Y : Set (Fin (k + q) → M)) (d : Fin l → M) :
    fibK (frontJ J Y) d = sliceJ J Y d := by
  ext w
  simp only [fibK, frontJ, sliceJ, Set.mem_setOf_eq, restF_insK]
  have e1 : ∀ i, insK (k := k) (q := q) d w (Fin.castAdd q (Fin.castAdd k i)) = d i := by
    intro i; simp only [insK, Fin.append_left]
  have e2 : ∀ j, insK d w (Fin.natAdd (l + k) j) = w (Fin.natAdd k j) := by
    intro j; simp only [insK, Fin.append_right]
  simp only [e1, e2]
  exact and_congr_right fun _ => forall_congr' fun _ => eq_comm

theorem tkDef_frontJ (J : Fin l → Fin q) {Y : Set (Fin (k + q) → M)} (hY : D.TKDef S Y) :
    D.TKDef S (frontJ J Y) := by
  have h1 : D.TKDef S {z : Fin (l + k + q) → M | restF z ∈ Y} := by
    have hm : D.TKFunV S (restF (l := l) (k := k) (q := q) (M := M)) := by
      refine tkFunV_of_coords fun z => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp only [restF, Fin.append_left]; exact tkFun1_var _
      · simp only [restF, Fin.append_right]; exact tkFun1_var _
    exact hm.preimage hY
  have h2 : D.TKDef S {z : Fin (l + k + q) → M |
      ∀ i, z (Fin.castAdd q (Fin.castAdd k i)) = z (Fin.natAdd (l + k) (J i))} := by
    refine (tkDef_iInter fun i : Fin l => tkDef_eq (D := D) (P := S)
      (tkFun1_var (Fin.castAdd q (Fin.castAdd k i) : Fin (l + k + q)))
      (tkFun1_var (Fin.natAdd (l + k) (J i) : Fin (l + k + q)))).congr ?_
    ext z; simp only [Set.mem_iInter, Set.mem_setOf_eq]
  exact h1.inter h2

theorem restF_append (a : Fin (l + k) → M) (c : Fin q → M) :
    restF (Fin.append a c : Fin (l + k + q) → M) =
      Fin.append (fun i => a (Fin.natAdd l i)) c := by
  funext z
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [restF, Fin.append_left]
  · simp only [restF, Fin.append_right]

theorem vfib_frontJ (J : Fin l → Fin q) (Y : Set (Fin (k + q) → M)) (a : Fin (l + k) → M) :
    vfib (frontJ J Y) a ⊆ vfib Y (fun i => a (Fin.natAdd l i)) := by
  intro c hc
  have h1 : restF (Fin.append a c : Fin (l + k + q) → M) ∈ Y := hc.1
  rwa [restF_append] at h1

theorem kTail_frontJ (J : Fin l → Fin q) {Y : Set (Fin (k + q) → M)} (hK : D.KTail Y) :
    D.KTail (frontJ J Y) := fun a c hc => hK _ c (vfib_frontJ J Y a hc)

end Front

/-! ### Carrying a step along -/

section FrontStep

variable {l n₀ q r : ℕ}

theorem snoc_natAdd_eq (a : Fin (l + n₀) → M) (t : M) (i : Fin (n₀ + 1)) :
    (Fin.snoc a t : Fin (l + n₀ + 1) → M) (Fin.natAdd l i) =
      Fin.snoc (α := fun _ => M) (fun i => a (Fin.natAdd l i)) t i := by
  induction i using Fin.lastCases with
  | last =>
    show (Fin.snoc a t : Fin (l + n₀ + 1) → M) (Fin.last (l + n₀)) = _
    rw [Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    show (Fin.snoc a t : Fin (l + n₀ + 1) → M) (Fin.castSucc (Fin.natAdd l i)) = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem append_snoc_castAdd_natAdd (a : Fin (l + n₀) → M) (t : M) (v : Fin q → M)
    (i : Fin (n₀ + 1)) :
    (Fin.append (Fin.snoc a t) v : Fin (l + n₀ + 1 + q) → M) (Fin.castAdd q (Fin.natAdd l i)) =
      Fin.snoc (α := fun _ => M) (fun i => a (Fin.natAdd l i)) t i := by
  induction i using Fin.lastCases with
  | last =>
    have e : (Fin.castAdd q (Fin.natAdd l (Fin.last n₀)) : Fin (l + n₀ + 1 + q)) =
        Fin.castAdd q (Fin.last (l + n₀)) := Fin.ext rfl
    rw [e, Fin.append_left, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    have e : (Fin.castAdd q (Fin.natAdd l i.castSucc) : Fin (l + n₀ + 1 + q)) =
        Fin.castAdd q (Fin.natAdd l i).castSucc := Fin.ext rfl
    rw [e, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem append_snoc_castAdd_castAdd (a : Fin (l + n₀) → M) (t : M) (v : Fin q → M) (i : Fin l) :
    (Fin.append (Fin.snoc a t) v : Fin (l + n₀ + 1 + q) → M)
      (Fin.castAdd q (Fin.castAdd (n₀ + 1) i)) = a (Fin.castAdd n₀ i) := by
  have e : (Fin.castAdd q (Fin.castAdd (n₀ + 1) i) : Fin (l + n₀ + 1 + q)) =
      Fin.castAdd q (Fin.castAdd n₀ i).castSucc := Fin.ext rfl
  rw [e, Fin.append_left, Fin.snoc_castSucc]

theorem append_snoc_natAdd (a : Fin (l + n₀) → M) (t : M) (v : Fin q → M) (j : Fin q) :
    (Fin.append (Fin.snoc a t) v : Fin (l + n₀ + 1 + q) → M) (Fin.natAdd (l + (n₀ + 1)) j) =
      v j := by
  have e : (Fin.natAdd (l + (n₀ + 1)) j : Fin (l + n₀ + 1 + q)) = Fin.natAdd (l + n₀ + 1) j :=
    Fin.ext rfl
  rw [e, Fin.append_right]

theorem fib1_frontJ (J : Fin l → Fin q) (Y : Set (Fin (n₀ + 1 + q) → M)) (a : Fin (l + n₀) → M) :
    fib1 (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) a =
      {y | y ∈ fib1 Y (fun i => a (Fin.natAdd l i)) ∧
        ∀ i, y (J i).succ = a (Fin.castAdd n₀ i)} := by
  ext y
  show (restF (k := n₀ + 1) (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) :
      Fin (l + n₀ + 1 + q) → M) ∈ Y ∧ ∀ i, (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) :
        Fin (l + n₀ + 1 + q) → M) (Fin.castAdd q (Fin.castAdd (n₀ + 1) i)) =
      (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) : Fin (l + n₀ + 1 + q) → M)
        (Fin.natAdd (l + (n₀ + 1)) (J i))) ↔
    (Fin.append (Fin.snoc (fun i => a (Fin.natAdd l i)) (y 0)) (Fin.tail y) ∈ Y ∧
      ∀ i, y (J i).succ = a (Fin.castAdd n₀ i))
  have e1 : restF (k := n₀ + 1) (Fin.append (Fin.snoc a (y 0)) (Fin.tail y) :
      Fin (l + n₀ + 1 + q) → M) = Fin.append (Fin.snoc (fun i => a (Fin.natAdd l i)) (y 0))
        (Fin.tail y) := by
    funext z
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simp only [restF, Fin.append_left]
      exact snoc_natAdd_eq a (y 0) i
    · simp only [restF, Fin.append_right]
      exact append_snoc_natAdd a (y 0) (Fin.tail y) j
  rw [e1]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [append_snoc_castAdd_castAdd, append_snoc_natAdd]
  simp only [Fin.tail]
  exact eq_comm

/-- A step carried to the copy in front. -/
def gF (g : (Fin n₀ → M) → (Fin (q + 1) → M) → M) :
    (Fin (l + n₀) → M) → (Fin (q + 1) → M) → M := fun a y => g (fun i => a (Fin.natAdd l i)) y

/-- A step carried to the copy in front. -/
def hF (h : (Fin n₀ → M) → (Fin (q + 1) → M) → (Fin r → M)) :
    (Fin (l + n₀) → M) → (Fin (q + 1) → M) → (Fin r → M) :=
  fun a y => h (fun i => a (Fin.natAdd l i)) y

theorem image_frontJ (J : Fin l → Fin q) (Y : Set (Fin (n₀ + 1 + q) → M))
    (g : (Fin n₀ → M) → (Fin (q + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (q + 1) → M) → (Fin r → M)) (a : Fin (l + n₀) → M) :
    stepMap (gF (l := l) g) (hF (l := l) h) a '' fib1 (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) a =
      cslV (stepMap g h (fun i => a (Fin.natAdd l i)) '' fib1 Y (fun i => a (Fin.natAdd l i)))
        (fun i => Fin.castAdd r (J i).succ) (fun i => a (Fin.castAdd n₀ i)) := by
  rw [fib1_frontJ]
  ext w
  constructor
  · rintro ⟨y, ⟨hy, hyJ⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, fun i => ?_⟩
    show stepMap (gF (l := l) g) (hF (l := l) h) a y (Fin.castAdd r (J i).succ) =
      a (Fin.castAdd n₀ i)
    rw [← hyJ i]
    exact stepMap_castAdd_succ _ _ _ y (J i)
  · rintro ⟨⟨y, hy, rfl⟩, hv⟩
    refine ⟨y, ⟨hy, fun i => ?_⟩, rfl⟩
    have h1 : stepMap g h (fun i => a (Fin.natAdd l i)) y (Fin.castAdd r (J i).succ) =
        a (Fin.castAdd n₀ i) := hv i
    rwa [stepMap_castAdd_succ] at h1

theorem isStep_frontJ (J : Fin l → Fin q) {Y : Set (Fin (n₀ + 1 + q) → M)}
    {g : (Fin n₀ → M) → (Fin (q + 1) → M) → M}
    {h : (Fin n₀ → M) → (Fin (q + 1) → M) → (Fin r → M)} (hstep : D.IsStep S Y g h)
    (hK : D.KTail Y) :
    D.IsStep S (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) (gF (l := l) g) (hF (l := l) h) := by
  refine ⟨?_, fun a => ?_, fun a y hy => ?_, fun a => ?_⟩
  · have hm : D.TKFunV S fun x : Fin (l + n₀ + (q + 1)) → M =>
        (Fin.append (fun i => x (Fin.castAdd (q + 1) (Fin.natAdd l i)))
          (fun j => x (Fin.natAdd (l + n₀) j)) : Fin (n₀ + (q + 1)) → M) := by
      refine tkFunV_of_coords fun z => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) z
      · simp only [Fin.append_left]; exact tkFun1_var _
      · simp only [Fin.append_right]; exact tkFun1_var _
    convert hm.comp hstep.tkFun using 1
    funext x
    simp only [Function.comp_apply, stepMap, gF, hF, Fin.append_left, Fin.append_right]
  · rw [fib1_frontJ]; exact (hstep.inj _).mono fun y hy => hy.1
  · rw [fib1_frontJ] at hy; exact hstep.hK _ y hy.1
  · rw [image_frontJ]
    exact isRVPullback_of_satIn (satIn_cslV (fun w hw i => image_kΔ hK g h (J i) _ w hw) _)
      (hstep.pb _)

theorem cfib_frontJ (J : Fin l → Fin q) {Y : Set (Fin (n₀ + 1 + q) → M)} (hK : D.KTail Y)
    (g : (Fin n₀ → M) → (Fin (q + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (q + 1) → M) → (Fin r → M)) (a : Fin (l + n₀) → M) :
    D.cfib (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) (gF (l := l) g) (hF (l := l) h) a =
      cslV (D.cfib Y g h (fun i => a (Fin.natAdd l i)))
        (fun i => Fin.castSucc (Fin.castAdd r (J i).succ)) (fun i => a (Fin.castAdd n₀ i)) := by
  set X := stepMap g h (fun i => a (Fin.natAdd l i)) '' fib1 Y (fun i => a (Fin.natAdd l i))
    with hX
  have hp : ∀ w ∈ X, ∀ i, w (Fin.castAdd r (J i).succ) ∈ D.KΔ :=
    fun w hw i => image_kΔ hK g h (J i) _ w hw
  have hsat := satIn_cslV hp (fun i => a (Fin.castAdd n₀ i))
  have hcm : ∀ w ∈ cslV X (fun i => Fin.castAdd r (J i).succ) (fun i => a (Fin.castAdd n₀ i)),
      D.cmap0 (cslV X (fun i => Fin.castAdd r (J i).succ) (fun i => a (Fin.castAdd n₀ i)))
        (Fin.castAdd r 0) w = D.cmap0 X (Fin.castAdd r 0) w := by
    intro w hw
    have hf := frozen_of_satIn hsat hw
    unfold cmap0 flag0
    rw [hf]
  have hval : ∀ w ∈ X, ∀ i, D.cmap0 X (Fin.castAdd r 0) w
      (Fin.castSucc (Fin.castAdd r (J i).succ)) = w (Fin.castAdd r (J i).succ) := by
    intro w hw i
    simp only [cmap0, Fin.snoc_castSucc, lgv]
    exact D.lg_of_mem_KΔ (hp w hw i)
  simp only [cfib]
  rw [image_frontJ]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hcm w hw]
    exact ⟨⟨w, hw.1, rfl⟩, fun i => by rw [hval w hw.1]; exact hw.2 i⟩
  · rintro ⟨⟨w, hw, rfl⟩, hzV⟩
    have hw2 : ∀ i, w (Fin.castAdd r (J i).succ) = a (Fin.castAdd n₀ i) := fun i => by
      rw [← hval w hw]; exact hzV i
    exact ⟨w, ⟨hw, hw2⟩, hcm w ⟨hw, hw2⟩⟩

theorem contr_frontJ (J : Fin l → Fin q) {Y : Set (Fin (n₀ + 1 + q) → M)} (hK : D.KTail Y)
    (g : (Fin n₀ → M) → (Fin (q + 1) → M) → M)
    (h : (Fin n₀ → M) → (Fin (q + 1) → M) → (Fin r → M)) :
    D.contr (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) (gF (l := l) g) (hF (l := l) h) =
      frontJ (fun i => Fin.castSucc (Fin.castAdd r (J i).succ)) (D.contr Y g h) := by
  ext x
  show _ ∈ D.cfib (n₀ := l + n₀) (frontJ (k := n₀ + 1) J Y) (gF (l := l) g) (hF (l := l) h) _ ↔
    _
  rw [cfib_frontJ J hK]
  simp only [cslV, frontJ, contr, Set.mem_setOf_eq, restF, Fin.append_left, Fin.append_right]
  exact and_congr_right fun _ => forall_congr' fun _ => eq_comm

end FrontStep

/-- **The copy in front has the same class.** A standard contraction of `Y` gives one of
`frontJ J Y` with the same class. -/
theorem Hyp4X.contrVal_frontJ (H : D.Hyp4X S) {k q : ℕ} {Fl : Finset (Fin q)}
    {Y : Set (Fin (k + q) → M)} {c : DimEuler2} (hc : ContrVal S H.vdd k q Fl Y c) :
    D.TKDef S Y → D.KTail Y → ∀ {l : ℕ} (J : Fin l → Fin q),
      ContrVal S H.vdd (l + k) q Fl (frontJ J Y) c := by
  induction hc with
  | @nil q Fl Y =>
    intro hY hK l J
    have hrz : ∀ z : Fin (l + 0 + q) → M, restF (k := 0) z =
        Fin.append (Fin.elim0 : Fin 0 → M) (fun j => z (Fin.natAdd (l + 0) j)) := by
      intro z
      funext p
      refine Fin.addCases (fun i => i.elim0) (fun j => ?_) p
      simp only [restF, Fin.append_right]
    have hmem : ∀ z ∈ frontJ (k := 0) J Y, (fun j => z (Fin.natAdd (l + 0) j)) ∈ fib0 Y := by
      intro z hz
      have h1 := hz.1
      rw [hrz] at h1
      exact h1
    have hcoord : ∀ z ∈ frontJ (k := 0) J Y, ∀ p : Fin (l + 0 + q),
        z p = Fin.append (fun i => z (Fin.natAdd (l + 0) (J i)))
          (fun j => z (Fin.natAdd (l + 0) j)) p := by
      intro z hz p
      refine Fin.addCases (fun p => ?_) (fun j => ?_) p
      · refine Fin.addCases (fun i => ?_) (fun i => i.elim0) p
        rw [Fin.append_left]; exact hz.2 i
      · exact (Fin.append_right (fun i => z (Fin.natAdd (l + 0) (J i)))
          (fun j => z (Fin.natAdd (l + 0) j)) j).symm
    have hY0K : ∀ z ∈ fib0 Y, ∀ j, z j ∈ D.KΔ := fun z hz j => hK Fin.elim0 z hz j
    have hYK : ∀ z ∈ frontJ (k := 0) J Y, ∀ j, z j ∈ D.KΔ := by
      intro z hz j
      rw [hcoord z hz j]
      refine Fin.addCases (fun i => ?_) (fun j' => ?_) j
      · rw [Fin.append_left]; exact hY0K _ (hmem z hz) _
      · convert hY0K _ (hmem z hz) j' using 1
        exact Fin.append_right _ _ j'
    have hX := tkDef_frontJ (k := 0) J hY
    have h1 := H.contrVal_of_isRVPullback (l + 0) Fl hX (kTail_frontJ J hK)
      (isRVPullback_of_allKΔ hYK)
    have hv : τG H.vdd (Fl.map (Fin.natAddEmb (l + 0))) (frontJ (k := 0) J Y) =
        τG H.vdd Fl (fib0 Y) := by
      refine H.toHyp4K.τG_eq_of_bijOn_KΔ hX hYK hY0K (f := fun z j => z (Fin.natAdd (l + 0) j))
        (tkFunV_comp_map _) ⟨hmem, fun z hz z' hz' e => ?_, fun w hw => ?_⟩ ?_
      · funext p
        rw [hcoord z hz p, hcoord z' hz' p]
        have e' : ∀ j, z (Fin.natAdd (l + 0) j) = z' (Fin.natAdd (l + 0) j) :=
          fun j => congrFun e j
        simp only [e']
      · refine ⟨(Fin.append (fun i => w (J i)) w : Fin (l + q) → M), ⟨?_, fun i => ?_⟩, ?_⟩
        · show restF (k := 0) _ ∈ Y
          rw [hrz]
          have e2 : (fun j => (Fin.append (fun i => w (J i)) w : Fin (l + q) → M)
              (Fin.natAdd (l + 0) j)) = w := by
            funext j; exact Fin.append_right _ _ j
          rw [e2]; exact hw
        · have e3 : (Fin.castAdd q (Fin.castAdd 0 i) : Fin (l + 0 + q)) = Fin.castAdd q i :=
            Fin.ext rfl
          show (Fin.append (fun i => w (J i)) w : Fin (l + q) → M) (Fin.castAdd q (Fin.castAdd 0 i)) =
            (Fin.append (fun i => w (J i)) w : Fin (l + q) → M) (Fin.natAdd (l + 0) (J i))
          rw [e3, Fin.append_left]
          exact (Fin.append_right _ _ (J i)).symm
        · funext j; exact Fin.append_right _ _ j
      · intro z _
        unfold deg
        rw [Finset.filter_map, Finset.card_map]
        rfl
    rw [hv] at h1
    exact h1
  | @cons n₀ q r Fl Y g h c hstep hrest ih =>
    intro hY hK l J
    have h2 := ih (tkDef_contr hY hstep) (kTail_contr Y g h) (l := l)
      (fun i => Fin.castSucc (Fin.castAdd r (J i).succ))
    rw [← contr_frontJ J hK] at h2
    exact ContrVal.cons (isStep_frontJ J hstep hK) h2

/-- **Gluing over `KΔ`-coordinates.** If, for every `d`, the slices of `Y` and `Y'` where the
coordinates at `J`, `J'` are `d` have standard contractions over `𝕊⟨d⟩` with the same class, then
`Y` and `Y'` have standard contractions with the same class. -/
theorem Hyp4X.glue_slices (H : D.Hyp4X S) (hF : VdDFamily H.vdd) {l k q q' : ℕ}
    {Fl : Finset (Fin q)} {Fl' : Finset (Fin q')} {Y : Set (Fin (k + q) → M)}
    {Y' : Set (Fin (k + q') → M)} (J : Fin l → Fin q) (J' : Fin l → Fin q')
    (hY : D.TKDef S Y) (hY' : D.TKDef S Y') (hK : D.KTail Y) (hK' : D.KTail Y')
    (hfib : ∀ (d : Fin l → M) (c c' : DimEuler2),
      ContrVal (tkClosure D (S ∪ Set.range d)) H.vdd k q Fl (sliceJ J Y d) c →
      ContrVal (tkClosure D (S ∪ Set.range d)) H.vdd k q' Fl' (sliceJ J' Y' d) c' → c = c')
    {c c' : DimEuler2} (hc : ContrVal S H.vdd k q Fl Y c)
    (hc' : ContrVal S H.vdd k q' Fl' Y' c') : c = c' := by
  refine H.fiber_compare hF (tkDef_frontJ J hY) (tkDef_frontJ J' hY') (kTail_frontJ J hK)
    (kTail_frontJ J' hK') (fun d c₁ c₂ h₁ h₂ => ?_) (H.contrVal_frontJ hc hY hK J)
    (H.contrVal_frontJ hc' hY' hK' J')
  rw [fibK_frontJ] at h₁ h₂
  exact hfib d c₁ c₂ h₁ h₂

end TKVFModel

end PseudoExp.Section2
