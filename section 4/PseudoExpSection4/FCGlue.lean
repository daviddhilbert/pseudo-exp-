module

public import PseudoExpSection4.FCPoint

/-!
# Fibers made constant on polydiscs: gluing over the `rv`-discs

`Hyp4X.exists_fc`: for two `S`-definable families `Y ⊆ VF × KΔ^m`, `Z ⊆ VF × KΔ^{m'}`, there is an
`S`-definable injection `F : VF → VF × KΔ^K` onto an `RV`-pullback with one `VF`-coordinate such
that the fibers of `Y` and of `Z` are constant on the preimages of its polydiscs. This is the
bijection `F` of the proof of Lemma 4.21. On each `rv`-disc `{t | lg t = w}` it comes from
Theorem 3.8 (`Hyp4X.fc_point`); the pieces are described by `S`-definable families in the
parameter `w` (`Good`), glued by compactness (`Hyp4X.exists_finite_cover'`), tagged by `w`, and
followed by a special bijection onto an `RV`-pullback (Corollary 3.5), which keeps the fibers
constant.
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

section Good

variable {m m' : ℕ} (Y : Set (Fin (m + 1) → M)) (Z : Set (Fin (m' + 1) → M))

/-- The fibers of `Y` and `Z` over `t` and `t'` agree. -/
def SameFib (t t' : M) : Prop :=
  (∀ c, (Fin.cons t c : Fin (m + 1) → M) ∈ Y ↔ Fin.cons t' c ∈ Y) ∧
    (∀ c, (Fin.cons t c : Fin (m' + 1) → M) ∈ Z ↔ Fin.cons t' c ∈ Z)

/-- A good description of the map on the `rv`-disc of `w`: the graph `Γ ⊆ VF × VF^{r+1}` of an
injection of the disc whose image has its coordinates after the first in `KΔ`, with the fibers
constant on the `rv`-fibers of the image. -/
def Good (D : TKVFModel hT hexp M) (w : M) {r : ℕ} (Γ : Set (Fin (r + 1 + 1) → M)) : Prop :=
  (∀ x ∈ Γ, D.lg (x 0) = w) ∧
  (∀ t, D.lg t = w → ∃ x ∈ Γ, x 0 = t) ∧
  (∀ x ∈ Γ, ∀ x' ∈ Γ, x 0 = x' 0 → x = x') ∧
  (∀ x ∈ Γ, ∀ x' ∈ Γ, Fin.tail x = Fin.tail x' → x 0 = x' 0) ∧
  (∀ x ∈ Γ, ∀ l : Fin (r + 1), l ≠ 0 → x l.succ = D.lg (x l.succ)) ∧
  (∀ x ∈ Γ, ∀ x' ∈ Γ, D.lgv (Fin.tail x) = D.lgv (Fin.tail x') → SameFib Y Z (x 0) (x' 0))

/-- The parameters at which a family gives a good description. -/
def goodSet (D : TKVFModel hT hexp M) (r : ℕ) (Zf : Set (Fin 1 ⊕ Fin (r + 1 + 1) → M)) :
    Set (Fin 1 → M) :=
  {v | Good Y Z D (v 0) (fib Zf v)}

end Good

theorem tkDef_imp_const {P : Set M} {α : Type*} {X : Set (α → M)} (Q : Prop) (h : D.TKDef P X) :
    D.TKDef P {w | Q → w ∈ X} := by
  by_cases hQ : Q
  · simpa [hQ] using h
  · simpa [hQ] using (tkDef_univ (D := D) (P := P) (α := α))

theorem tkDef_comp_mem {P : Set M} {α β : Type*} {X : Set (β → M)} (hX : D.TKDef P X)
    (g : β → α) : D.TKDef P {w : α → M | w ∘ g ∈ X} :=
  hX.preimage_comp g

/-- **The good parameters form a definable set.** -/
theorem tkDef_goodSet {m m' : ℕ} {Y : Set (Fin (m + 1) → M)} {Z : Set (Fin (m' + 1) → M)}
    (hY : D.TKDef S Y) (hZ : D.TKDef S Z) (r : ℕ) {Zf : Set (Fin 1 ⊕ Fin (r + 1 + 1) → M)}
    (hZf : D.TKDef S Zf) : D.TKDef S (goodSet Y Z D r Zf) := by
  classical
  -- (1) the first coordinate lies in the disc
  have h1 : D.TKDef S {v : Fin 1 → M | ∀ x : Fin (r + 1 + 1) → M, Sum.elim v x ∈ Zf → D.lg (x 0) = v 0} := by
    refine tkDef_forall (R := fun v x => Sum.elim v x ∈ Zf → D.lg (x 0) = v 0) ?_
    refine (hZf.imp (tkDef_eq (tkFun1_var (Sum.inr (0 : Fin (r + 1 + 1)))).lg
      (tkFun1_var (Sum.inl (0 : Fin 1))))).congr ?_
    ext w; simp [Sum.elim_comp_inl_inr]
  -- (2) the disc is covered
  have h2 : D.TKDef S {v : Fin 1 → M |
      ∀ t : Fin 1 → M, D.lg (t 0) = v 0 → ∃ x : Fin (r + 1 + 1) → M, Sum.elim v x ∈ Zf ∧ x 0 = t 0} := by
    refine tkDef_forall (R := fun v t => D.lg (t 0) = v 0 →
      ∃ x : Fin (r + 1 + 1) → M, Sum.elim v x ∈ Zf ∧ x 0 = t 0) ?_
    refine (tkDef_eq (tkFun1_var (Sum.inr 0)).lg (tkFun1_var (Sum.inl 0))).imp ?_ |>.congr rfl
    refine tkDef_exists (R := fun (w : Fin 1 ⊕ Fin 1 → M) (x : Fin (r + 1 + 1) → M) =>
      Sum.elim (w ∘ Sum.inl) x ∈ Zf ∧ x 0 = w (Sum.inr 0)) ?_
    refine ((tkDef_comp_mem hZf (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr)).inter
      (tkDef_eq (tkFun1_var (Sum.inr 0)) (tkFun1_var (Sum.inl (Sum.inr 0))))).congr ?_
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_apply]
    constructor
    · rintro ⟨h, e⟩
      refine ⟨?_, e⟩
      convert h using 1
      funext q; rcases q with q | q <;> rfl
    · rintro ⟨h, e⟩
      refine ⟨?_, e⟩
      convert h using 1
      funext q; rcases q with q | q <;> rfl
  -- (3), (4), (5), (6): conditions on pairs of points
  have hpair : ∀ R : (Fin (r + 1 + 1) → M) → (Fin (r + 1 + 1) → M) → Prop,
      D.TKDef S {w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M | R (w ∘ Sum.inl) (w ∘ Sum.inr)} →
      D.TKDef S {v : Fin 1 → M | ∀ x x' : Fin (r + 1 + 1) → M, Sum.elim v x ∈ Zf → Sum.elim v x' ∈ Zf →
        R x x'} := by
    intro R hR
    refine tkDef_forall (β := Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1)) (R := fun v (y : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M) =>
      Sum.elim v (y ∘ Sum.inl) ∈ Zf → Sum.elim v (y ∘ Sum.inr) ∈ Zf →
        R (y ∘ Sum.inl) (y ∘ Sum.inr)) ?_ |>.congr ?_
    · refine (tkDef_comp_mem hZf (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)))).imp
        ((tkDef_comp_mem hZf (Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j)))).imp
          (tkDef_comp_mem hR Sum.inr)) |>.congr ?_
      ext w
      simp only [Set.mem_ofPred_eq]
      have e1 : w ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j)) =
          Sum.elim (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
        funext q; rcases q with q | q <;> rfl
      have e2 : w ∘ Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j)) =
          Sum.elim (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inr) := by
        funext q; rcases q with q | q <;> rfl
      rw [e1, e2]
    · ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h x x' hx hx'
        have := h (Sum.elim x x')
        simpa using this hx hx'
      · intro h y hy hy'
        exact h _ _ hy hy'
  have h3 := hpair (fun x x' => x 0 = x' 0 → x = x')
    ((tkDef_eq (tkFun1_var (Sum.inl 0)) (tkFun1_var (Sum.inr 0))).imp
      (tkDef_eqV (tkFunV_comp_map Sum.inl) (tkFunV_comp_map Sum.inr)))
  have h4 := hpair (fun x x' => Fin.tail x = Fin.tail x' → x 0 = x' 0)
    ((tkDef_eqV (tkFunV_comp_map (fun l : Fin (r + 1) => Sum.inl l.succ))
      (tkFunV_comp_map (fun l : Fin (r + 1) => Sum.inr l.succ))).imp
      (tkDef_eq (tkFun1_var (Sum.inl 0)) (tkFun1_var (Sum.inr 0))) |>.congr (by
        ext w; simp [Fin.tail, funext_iff]))
  have h5 : D.TKDef S {v : Fin 1 → M | ∀ x : Fin (r + 1 + 1) → M, Sum.elim v x ∈ Zf →
      ∀ l : Fin (r + 1), l ≠ 0 → x l.succ = D.lg (x l.succ)} := by
    refine tkDef_forall (R := fun v x => Sum.elim v x ∈ Zf →
      ∀ l : Fin (r + 1), l ≠ 0 → x l.succ = D.lg (x l.succ)) ?_
    refine (hZf.imp (tkDef_iInter fun l : Fin (r + 1) => tkDef_imp_const (l ≠ 0)
      (tkDef_eq (tkFun1_var (Sum.inr l.succ : Fin 1 ⊕ Fin (r + 1 + 1)))
        (tkFun1_var (Sum.inr l.succ : Fin 1 ⊕ Fin (r + 1 + 1))).lg))).congr ?_
    ext w; simp [Sum.elim_comp_inl_inr]
  have hsame : D.TKDef S {w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M | SameFib Y Z (w (Sum.inl 0)) (w (Sum.inr 0))} := by
    have hY1 : D.TKDef S {w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M | ∀ c : Fin m → M,
        (Fin.cons (w (Sum.inl 0)) c : Fin (m + 1) → M) ∈ Y ↔ Fin.cons (w (Sum.inr 0)) c ∈ Y} := by
      refine tkDef_forall (D := D) (P := S) (R := fun (w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M) (c : Fin m → M) =>
        ((Fin.cons (w (Sum.inl 0)) c : Fin (m + 1) → M) ∈ Y ↔ Fin.cons (w (Sum.inr 0)) c ∈ Y)) ?_
      have ha := tkDef_comp_mem hY (Fin.cases (Sum.inl (Sum.inl (0 : Fin (r + 1 + 1)))) Sum.inr :
        Fin (m + 1) → (Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1)) ⊕ Fin m)
      have hb := tkDef_comp_mem hY (Fin.cases (Sum.inl (Sum.inr (0 : Fin (r + 1 + 1)))) Sum.inr :
        Fin (m + 1) → (Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1)) ⊕ Fin m)
      refine ((ha.imp hb).inter (hb.imp ha)).congr ?_
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      have e1 : w ∘ (Fin.cases (Sum.inl (Sum.inl 0)) Sum.inr : Fin (m + 1) → _) =
          Fin.cons (w (Sum.inl (Sum.inl 0))) (w ∘ Sum.inr) := by
        funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
      have e2 : w ∘ (Fin.cases (Sum.inl (Sum.inr 0)) Sum.inr : Fin (m + 1) → _) =
          Fin.cons (w (Sum.inl (Sum.inr 0))) (w ∘ Sum.inr) := by
        funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
      rw [e1, e2]
      exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun h => ⟨h.1, h.2⟩⟩
    have hZ1 : D.TKDef S {w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M | ∀ c : Fin m' → M,
        (Fin.cons (w (Sum.inl 0)) c : Fin (m' + 1) → M) ∈ Z ↔ Fin.cons (w (Sum.inr 0)) c ∈ Z} := by
      refine tkDef_forall (D := D) (P := S) (R := fun (w : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1) → M) (c : Fin m' → M) =>
        ((Fin.cons (w (Sum.inl 0)) c : Fin (m' + 1) → M) ∈ Z ↔ Fin.cons (w (Sum.inr 0)) c ∈ Z)) ?_
      have ha := tkDef_comp_mem hZ (Fin.cases (Sum.inl (Sum.inl (0 : Fin (r + 1 + 1)))) Sum.inr :
        Fin (m' + 1) → (Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1)) ⊕ Fin m')
      have hb := tkDef_comp_mem hZ (Fin.cases (Sum.inl (Sum.inr (0 : Fin (r + 1 + 1)))) Sum.inr :
        Fin (m' + 1) → (Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1)) ⊕ Fin m')
      refine ((ha.imp hb).inter (hb.imp ha)).congr ?_
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      have e1 : w ∘ (Fin.cases (Sum.inl (Sum.inl 0)) Sum.inr : Fin (m' + 1) → _) =
          Fin.cons (w (Sum.inl (Sum.inl 0))) (w ∘ Sum.inr) := by
        funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
      have e2 : w ∘ (Fin.cases (Sum.inl (Sum.inr 0)) Sum.inr : Fin (m' + 1) → _) =
          Fin.cons (w (Sum.inl (Sum.inr 0))) (w ∘ Sum.inr) := by
        funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
      rw [e1, e2]
      exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun h => ⟨h.1, h.2⟩⟩
    exact (hY1.inter hZ1).congr (by ext w; rfl)
  have h6 := hpair (fun x x' => D.lgv (Fin.tail x) = D.lgv (Fin.tail x') →
      SameFib Y Z (x 0) (x' 0))
    ((tkDef_lgv_eq (tkFunV_comp_map (fun l : Fin (r + 1) => (Sum.inl l.succ : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1))))
      (tkFunV_comp_map (fun l : Fin (r + 1) => (Sum.inr l.succ : Fin (r + 1 + 1) ⊕ Fin (r + 1 + 1))))).imp hsame
      |>.congr (by ext w; rfl))
  refine (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))).congr ?_
  ext v
  simp only [goodSet, Good, fib, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨fun x hx => g1 x hx, fun t ht => ?_, fun x hx x' hx' => g3 x x' hx hx',
      fun x hx x' hx' => g4 x x' hx hx', fun x hx => g5 x hx,
      fun x hx x' hx' => g6 x x' hx hx'⟩
    obtain ⟨x, hx, e⟩ := g2 (fun _ => t) ht
    exact ⟨x, hx, e⟩
  · rintro ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨fun x hx => g1 x hx, fun t ht => ?_, fun x x' hx hx' => g3 x hx x' hx',
      fun x x' hx hx' => g4 x hx x' hx', fun x hx => g5 x hx,
      fun x x' hx hx' => g6 x hx x' hx'⟩
    obtain ⟨x, hx, e⟩ := g2 (t 0) ht
    exact ⟨x, hx, e⟩

/-- **Fibers constant on polydiscs** (the bijection `F` of the proof of Lemma 4.21): an
`S`-definable injection of `VF` onto an `S`-definable `RV`-pullback with one `VF`-coordinate,
such that points whose images lie in the same `rv`-fiber have the same fibers in `Y` and in
`Z`. -/
theorem Hyp4X.exists_fc (H : D.Hyp4X S) {m m' : ℕ} {Y : Set (Fin (m + 1) → M)}
    {Z : Set (Fin (m' + 1) → M)} (hY : D.TKDef S Y) (hZ : D.TKDef S Z)
    (hYK : ∀ y ∈ Y, ∀ j : Fin m, y j.succ ∈ D.KΔ) (hZK : ∀ y ∈ Z, ∀ j : Fin m', y j.succ ∈ D.KΔ) :
    ∃ (K : ℕ) (o : Fin K) (Fm : M → (Fin K → M)), o.val = 0 ∧
      D.TKFunV S (fun v : Fin 1 → M => Fm (v 0)) ∧ Function.Injective Fm ∧
      D.IsRVPullback (Set.range Fm) ∧ D.TKDef S (Set.range Fm) ∧ D.OneVFAt (Set.range Fm) o ∧
      ∀ t t', D.lgv (Fm t) = D.lgv (Fm t') → SameFib Y Z t t' := by
  classical
  have hS := H.closed
  -- the parameters: the points of `KΔ`
  set B : Set (Fin 1 → M) := {v | D.lg (v 0) = v 0}
  have hB : D.TKDef S B := tkDef_eq (tkFun1_var 0).lg (tkFun1_var 0)
  have hex : ∀ v ∈ B, ∃ r, ∃ Zf : Set (Fin 1 ⊕ Fin (r + 1 + 1) → M), D.TKDef S Zf ∧
      v ∈ goodSet Y Z D r Zf := by
    intro v hv
    set w := v 0
    have hw : w ∈ D.KΔ := by
      have h : D.lg w = w := hv
      rw [← h]; exact D.lg_mem_KΔ _
    obtain ⟨r, Fw, hdef, hinj, -, hone, hconst⟩ := H.fc_point hY hZ hYK hZK hw
    let Γ : Set (Fin (r + 1 + 1) → M) := {x | D.lg (x 0) = w ∧ Fin.tail x = Fw (x 0)}
    have hrange : Set.range v = {w} := by
      rw [Set.range_unique]; rfl
    have hΓ : D.TKDef (tkClosure D (S ∪ Set.range v)) Γ := by
      rw [hrange]
      have hwS : w ∈ tkClosure D (S ∪ {w}) := subset_tkClosure _ (Or.inr rfl)
      have h0 : D.TKFunV (tkClosure D (S ∪ {w})) fun x : Fin (r + 1 + 1) → M =>
          Fw (x 0) := by
        have := (tkFunV_comp_map (D := D) (P := tkClosure D (S ∪ {w}))
          (fun _ : Fin 1 => (0 : Fin (r + 1 + 1)))).comp hdef
        exact this
      exact (tkDef_eq (tkFun1_var 0).lg (tkFun1_const hwS)).inter
        (tkDef_eqV (tkFunV_comp_map Fin.succ) h0)
    obtain ⟨Zf, hZf, hfib⟩ := exists_family v hΓ
    refine ⟨r, Zf, hZf, ?_⟩
    show Good Y Z D (v 0) (fib Zf v)
    rw [hfib]
    refine ⟨fun x hx => hx.1, fun t ht => ⟨Fin.cons t (Fw t), ⟨ht, by simp⟩, rfl⟩,
      fun x hx x' hx' e => ?_, fun x hx x' hx' e => ?_, fun x hx l hl => ?_,
      fun x hx x' hx' e => ?_⟩
    · rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', hx.2, hx'.2, e]
    · rw [hx.2, hx'.2] at e
      exact hinj hx.1 hx'.1 e
    · have := hone (Fw (x 0)) ⟨x 0, hx.1, rfl⟩ l hl
      rw [← hx.2] at this
      exact this
    · rw [hx.2, hx'.2] at e
      obtain ⟨h1, h2⟩ := hconst _ _ hx.1 hx'.1 e
      exact ⟨fun c => Set.ext_iff.mp h1 c, fun c => Set.ext_iff.mp h2 c⟩
  obtain ⟨p, rs, Zfs, hZfs, hcov⟩ := H.exists_finite_cover' hB (fun r => r + 1 + 1)
    (fun r Zf => goodSet Y Z D r Zf) (fun r Zf hZf => tkDef_goodSet hY hZ r hZf) hex
  set W' : Fin p → Set (Fin 1 → M) := fun j => goodSet Y Z D (rs j) (Zfs j)
  have hW' : ∀ j, D.TKDef S (W' j) := fun j => tkDef_goodSet hY hZ (rs j) (hZfs j)
  have hBv : ∀ w : M, w ∈ D.KΔ → (fun _ : Fin 1 => w) ∈ B := fun w hw => D.lg_of_mem_KΔ hw
  obtain ⟨j₀, -⟩ := hcov _ (hBv 0 (D.lg_zero ▸ D.lg_mem_KΔ 0))
  -- the first good scheme at `w`, and the point over `t`
  let jOf : M → Fin p := fun w =>
    if h : ∃ j, (fun _ : Fin 1 => w) ∈ firstPiece W' j then Classical.choose h else j₀
  have hjOf : ∀ w : M, w ∈ D.KΔ → (fun _ : Fin 1 => w) ∈ firstPiece W' (jOf w) := by
    intro w hw
    have h : ∃ j, (fun _ : Fin 1 => w) ∈ firstPiece W' j := exists_firstPiece (hcov _ (hBv w hw))
    simp only [jOf, dif_pos h]
    exact Classical.choose_spec h
  have hgood : ∀ w : M, w ∈ D.KΔ →
      Good Y Z D w (fib (Zfs (jOf w)) (fun _ : Fin 1 => w)) := fun w hw =>
    (firstPiece_subset W' _ (hjOf w hw) : _)
  let ptOf : (w t : M) → Fin (rs (jOf w) + 1 + 1) → M := fun w t =>
    if h : ∃ x ∈ fib (Zfs (jOf w)) (fun _ : Fin 1 => w), x 0 = t then Classical.choose h else 0
  have hpt : ∀ t : M, ptOf (D.lg t) t ∈ fib (Zfs (jOf (D.lg t))) (fun _ : Fin 1 => D.lg t) ∧
      ptOf (D.lg t) t 0 = t := by
    intro t
    have h := (hgood _ (D.lg_mem_KΔ t)).2.1 t rfl
    simp only [ptOf, dif_pos h]
    exact Classical.choose_spec h
  -- the glued map, tagged by `w`
  set R := Finset.univ.sup rs
  have hrR : ∀ j, rs j ≤ R := fun j => Finset.le_sup (Finset.mem_univ j)
  let G1 : M → M → Fin (R + 1 + 1) → M := fun w t =>
    Fin.snoc (fun l : Fin (R + 1) =>
      if hl : l.val < rs (jOf w) + 1 then Fin.tail (ptOf w t) ⟨l.val, hl⟩ else 0) w
  let G0 : M → Fin (R + 1 + 1) → M := fun t => G1 (D.lg t) t
  have hG0last : ∀ t, G0 t (Fin.last _) = D.lg t := fun t => by simp [G0, G1]
  have hG0low : ∀ t (l : Fin (R + 1)), (hl : l.val < rs (jOf (D.lg t)) + 1) →
      G0 t l.castSucc = ptOf (D.lg t) t (Fin.succ ⟨l.val, hl⟩) := fun t l hl => by
    show G1 (D.lg t) t l.castSucc = _
    simp only [G1, Fin.snoc_castSucc, dif_pos hl]
    rfl
  have hG0high : ∀ t (l : Fin (R + 1)), ¬ l.val < rs (jOf (D.lg t)) + 1 →
      G0 t l.castSucc = 0 := fun t l hl => by
    show G1 (D.lg t) t l.castSucc = _
    simp only [G1, Fin.snoc_castSucc, dif_neg hl]
  -- the tails of the points determine the glued values, and conversely
  have hsameTail : ∀ t t', D.lg t = D.lg t' → (∀ l : Fin (R + 1), G0 t l.castSucc = G0 t' l.castSucc) →
      Fin.tail (ptOf (D.lg t) t) = Fin.tail (ptOf (D.lg t) t') := by
    intro t t' hw hl
    funext q
    have hq : (q : ℕ) < R + 1 := lt_of_lt_of_le q.isLt (by have := hrR (jOf (D.lg t)); omega)
    have := hl ⟨q.val, hq⟩
    rw [hG0low t ⟨q.val, hq⟩ q.isLt] at this
    have h' : G0 t' (⟨q.val, hq⟩ : Fin (R + 1)).castSucc =
        G1 (D.lg t) t' (⟨q.val, hq⟩ : Fin (R + 1)).castSucc := by
      show G1 (D.lg t') t' _ = _; rw [← hw]
    rw [h'] at this
    simp only [G1, Fin.snoc_castSucc, dif_pos q.isLt] at this
    simpa [Fin.tail] using this
  have hpt' : ∀ t t' : M, D.lg t' = D.lg t →
      ptOf (D.lg t) t' ∈ fib (Zfs (jOf (D.lg t))) (fun _ : Fin 1 => D.lg t) ∧
        ptOf (D.lg t) t' 0 = t' := by
    intro t t' h
    have := hpt t'
    rw [h] at this
    exact this
  -- definability of the glued map
  have hG0def : D.TKFunV S fun v : Fin 1 → M => G0 (v 0) := by
    have hpieces : ∀ j : Fin p, D.TKDef S {u : Fin 1 ⊕ Fin (R + 1 + 1) → M |
        (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) ∈ firstPiece W' j ∧
        ∃ x : Fin (rs j + 1 + 1) → M, x ∈ fib (Zfs j) (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) ∧
          x 0 = u (Sum.inl 0) ∧
          u ∘ Sum.inr = Fin.snoc (fun l : Fin (R + 1) =>
            if hl : l.val < rs j + 1 then Fin.tail x ⟨l.val, hl⟩ else 0) (D.lg (u (Sum.inl 0)))} := by
      intro j
      have hw : D.TKFunV S fun u : Fin 1 ⊕ Fin (R + 1 + 1) → M =>
          (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) :=
        tkFunV_of_coords fun _ => (tkFun1_var (Sum.inl 0)).lg
      refine (hw.preimage (tkDef_firstPiece hW' j)).inter ?_
      refine tkDef_exists (R := fun (u : Fin 1 ⊕ Fin (R + 1 + 1) → M) (x : Fin (rs j + 1 + 1) → M) =>
        x ∈ fib (Zfs j) (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) ∧ x 0 = u (Sum.inl 0) ∧
          u ∘ Sum.inr = Fin.snoc (fun l : Fin (R + 1) =>
            if hl : l.val < rs j + 1 then Fin.tail x ⟨l.val, hl⟩ else 0) (D.lg (u (Sum.inl 0)))) ?_
      have hm : D.TKFunV S fun y : (Fin 1 ⊕ Fin (R + 1 + 1)) ⊕ Fin (rs j + 1 + 1) → M =>
          (Sum.elim (fun _ : Fin 1 => D.lg (y (Sum.inl (Sum.inl 0)))) (y ∘ Sum.inr) :
            Fin 1 ⊕ Fin (rs j + 1 + 1) → M) := by
        refine tkFunV_of_coords fun q => ?_
        rcases q with q | q
        · exact (tkFun1_var _).lg
        · exact tkFun1_var _
      have hrhs : D.TKFunV S fun y : (Fin 1 ⊕ Fin (R + 1 + 1)) ⊕ Fin (rs j + 1 + 1) → M =>
          (Fin.snoc (fun l : Fin (R + 1) => if hl : l.val < rs j + 1 then
            Fin.tail (y ∘ Sum.inr) ⟨l.val, hl⟩ else 0) (D.lg (y (Sum.inl (Sum.inl 0)))) :
            Fin (R + 1 + 1) → M) := by
        refine tkFunV_of_coords fun q => ?_
        induction q using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact (tkFun1_var _).lg
        | cast l =>
          simp only [Fin.snoc_castSucc]
          by_cases hl : l.val < rs j + 1
          · simp only [hl, dite_true, Fin.tail, Function.comp_apply]; exact tkFun1_var _
          · simp only [hl, dite_false]; exact tkFun1_zero'
      refine ((hm.preimage (hZfs j)).inter ((tkDef_eq (tkFun1_var (Sum.inr 0))
        (tkFun1_var (Sum.inl (Sum.inl 0)))).inter
        (tkDef_eqV (tkFunV_comp_map (fun q => Sum.inl (Sum.inr q))) hrhs))).congr ?_
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, fib]
      rfl
    have e : {u : Fin 1 ⊕ Fin (R + 1 + 1) → M | u ∘ Sum.inr = G0 ((u ∘ Sum.inl) 0)} =
        ⋃ j : Fin p, {u : Fin 1 ⊕ Fin (R + 1 + 1) → M |
          (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) ∈ firstPiece W' j ∧
          ∃ x : Fin (rs j + 1 + 1) → M, x ∈ fib (Zfs j) (fun _ : Fin 1 => D.lg (u (Sum.inl 0))) ∧
            x 0 = u (Sum.inl 0) ∧
            u ∘ Sum.inr = Fin.snoc (fun l : Fin (R + 1) =>
              if hl : l.val < rs j + 1 then Fin.tail x ⟨l.val, hl⟩ else 0)
              (D.lg (u (Sum.inl 0)))} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Function.comp_apply]
      set t := u (Sum.inl 0)
      constructor
      · intro h
        refine ⟨jOf (D.lg t), hjOf _ (D.lg_mem_KΔ t), ptOf (D.lg t) t, (hpt t).1, (hpt t).2, ?_⟩
        rw [h]
      · rintro ⟨j, hj, x, hx, hx0, hu⟩
        have hjj : j = jOf (D.lg t) := firstPiece_disjoint hj (hjOf _ (D.lg_mem_KΔ t))
        subst hjj
        have hxx : x = ptOf (D.lg t) t :=
          (hgood _ (D.lg_mem_KΔ t)).2.2.1 x hx _ (hpt t).1 (by rw [hx0, (hpt t).2])
        rw [hu, hxx]
    show D.TKDef S _
    let _ := D.toLTKStructure
    show (S.Definable (LTK L) {u : Fin 1 ⊕ Fin (R + 1 + 1) → M | u ∘ Sum.inr = G0 ((u ∘ Sum.inl) 0)})
    rw [e]
    exact Set.definable_iUnion_of_finite (fun j => hpieces j)
  -- properties of the glued map
  have hG0inj : Function.Injective G0 := by
    intro t t' h
    have hw : D.lg t = D.lg t' := by rw [← hG0last t, ← hG0last t', h]
    have htail := hsameTail t t' hw fun l => by rw [h]
    have := (hgood _ (D.lg_mem_KΔ t)).2.2.2.1 _ (hpt t).1 _ (hpt' t t' hw.symm).1 htail
    rw [(hpt t).2, (hpt' t t' hw.symm).2] at this
    exact this
  have hG0one : D.OneVFAt (Set.range G0) 0 := by
    rintro _ ⟨t, rfl⟩ q hq
    induction q using Fin.lastCases with
    | last => rw [hG0last]; exact (D.lg_lg t).symm
    | cast l =>
      by_cases hl : l.val < rs (jOf (D.lg t)) + 1
      · rw [hG0low t l hl]
        refine (hgood _ (D.lg_mem_KΔ t)).2.2.2.2.1 _ (hpt t).1 ⟨l.val, hl⟩ fun h0 => hq ?_
        exact Fin.ext (by simpa using congrArg Fin.val h0)
      · rw [hG0high t l hl, D.lg_zero]
  have hG0const : ∀ t t', D.lgv (G0 t) = D.lgv (G0 t') → SameFib Y Z t t' := by
    intro t t' h
    have hw : D.lg t = D.lg t' := by
      have := congrFun h (Fin.last _)
      simpa [lgv, hG0last, D.lg_lg] using this
    have h1 : D.lgv (Fin.tail (ptOf (D.lg t) t)) = D.lgv (Fin.tail (ptOf (D.lg t) t')) := by
      funext q
      have hq : (q : ℕ) < R + 1 := lt_of_lt_of_le q.isLt (by have := hrR (jOf (D.lg t)); omega)
      have := congrFun h (⟨q.val, hq⟩ : Fin (R + 1)).castSucc
      simp only [lgv] at this
      rw [hG0low t ⟨q.val, hq⟩ q.isLt] at this
      have h' : G0 t' (⟨q.val, hq⟩ : Fin (R + 1)).castSucc =
          G1 (D.lg t) t' (⟨q.val, hq⟩ : Fin (R + 1)).castSucc := by
        show G1 (D.lg t') t' _ = _; rw [← hw]
      rw [h'] at this
      simp only [G1, Fin.snoc_castSucc, dif_pos q.isLt] at this
      simpa [lgv, Fin.tail] using this
    have := (hgood _ (D.lg_mem_KΔ t)).2.2.2.2.2 _ (hpt t).1 _ (hpt' t t' hw.symm).1 h1
    rwa [(hpt t).2, (hpt' t t' hw.symm).2] at this
  -- a special bijection onto an `RV`-pullback (Corollary 3.5)
  have hrg : D.TKDef S (Set.range G0) := by
    have := tkDef_image (tkDef_univ (D := D) (P := S) (α := Fin 1)) hG0def
    refine this.congr ?_
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v 0, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨fun _ => t, rfl⟩
  obtain ⟨ℓ, Tc, -, hTv, hTpb⟩ := cor_3_5 H.yin H.tconvex H.res H.val hS H.gamma H.sat H.card hrg
  refine ⟨R + 1 + 1 + ℓ, Fin.castAdd ℓ 0, fun t => D.chainFun Tc (padPt ℓ (G0 t)), by simp,
    hG0def.comp (tkFunV_chain_pad hTv), ?_, ?_, ?_, ?_, ?_⟩
  · intro t t' h
    exact hG0inj ((chain_pad_injOn hTv) ⟨t, rfl⟩ ⟨t', rfl⟩ h)
  · have : Set.range (fun t => D.chainFun Tc (padPt ℓ (G0 t))) =
        D.chainFun Tc '' padTo ℓ (Set.range G0) := by
      ext z; simp only [Set.mem_range, padTo, Set.mem_image, exists_exists_eq_and]
    rw [this]; exact hTpb
  · have : Set.range (fun t => D.chainFun Tc (padPt ℓ (G0 t))) =
        D.chainFun Tc '' padTo ℓ (Set.range G0) := by
      ext z; simp only [Set.mem_range, padTo, Set.mem_image, exists_exists_eq_and]
    rw [this]
    exact TKFunV.image' hTv.tkFunV_chainFun (tkDef_padTo hrg ℓ)
  · have : Set.range (fun t => D.chainFun Tc (padPt ℓ (G0 t))) =
        D.chainFun Tc '' padTo ℓ (Set.range G0) := by
      ext z; simp only [Set.mem_range, padTo, Set.mem_image, exists_exists_eq_and]
    rw [this]
    exact GeoValid.oneVFAt_image hTv.geoValid (by simp) (oneVFAt_padTo hG0one ℓ)
  · intro t t' h
    have h1 := hTv.geoValid.lgv_eq_of_lgv_eq (z := padPt ℓ (G0 t)) (z' := padPt ℓ (G0 t'))
      ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨t', rfl⟩, rfl⟩ h
    refine hG0const t t' (funext fun q => ?_)
    have := congrFun h1 (Fin.castAdd ℓ q)
    simpa [lgv, padPt] using this

end TKVFModel

end PseudoExp.Section2
