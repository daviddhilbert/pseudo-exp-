module

public import PseudoExpSection4.Lemma417Derive

/-!
# Chains of relatively unary bijections in definable families

To glue the data that Yin I, Lemma 5.24 gives in the fibers of a `K`-partition, a chain of
relatively unary bijections is recorded by a definable family of maps over a parameter `d`.

* `JDef S F`: `F : (Fin k → M) → (Fin a → M) → (Fin b → M)` is definable jointly in the parameter
  and the argument. `exists_funFamily`: a map definable over `S ∪ range d` is the value at `d` of a
  jointly `S`-definable family.
* `FChain M k n m m'`: a chain of maps in families, with the targeted coordinates.
  `FChain.Valid D d X`: at the parameter `d`, the chain is a chain of relatively unary bijections
  on `X` (injective, keeping the other `VF`-coordinates, with `KΔ`-coordinates in `KΔ`).
* `FChain.toRUChain`, `FChain.ofRUChain`: chains in families and chains of relatively unary
  bijections at a parameter.
* `FChain.tkDef_valid`: for a definable family of sets, the parameters at which a definable chain
  is valid form a definable set.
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

/-! ### Jointly definable families of maps -/

variable (D) in
/-- `F` is definable jointly in the parameter and the argument. -/
def JDef (S : Set M) {k a b : ℕ} (F : (Fin k → M) → (Fin a → M) → (Fin b → M)) : Prop :=
  D.TKFunV S fun v : Fin k ⊕ Fin a → M => F (v ∘ Sum.inl) (v ∘ Sum.inr)

theorem tkFunV_elim_const {k a : ℕ} (d : Fin k → M) :
    D.TKFunV (S ∪ Set.range d) fun y : Fin a → M => (Sum.elim d y : Fin k ⊕ Fin a → M) := by
  refine tkFunV_of_coords fun z => ?_
  rcases z with i | j
  · exact tkFun1_const (Or.inr ⟨i, rfl⟩)
  · exact tkFun1_var j

theorem JDef.at {k a b : ℕ} {F : (Fin k → M) → (Fin a → M) → (Fin b → M)} (hF : D.JDef S F)
    (d : Fin k → M) : D.TKFunV (S ∪ Set.range d) (F d) :=
  (tkFunV_elim_const d).comp (hF.mono' Set.subset_union_left)

theorem JDef.mono {S' : Set M} {k a b : ℕ} {F : (Fin k → M) → (Fin a → M) → (Fin b → M)}
    (hF : D.JDef S F) (h : S ⊆ S') : D.JDef S' F := TKFunV.mono' hF h

/-- **A map definable over `S ∪ range d` is the value at `d` of a jointly `S`-definable
family.** -/
theorem exists_funFamily (hS0 : (0 : M) ∈ S) {k a b : ℕ} (d : Fin k → M)
    {G : (Fin a → M) → (Fin b → M)} (hG : D.TKFunV (S ∪ Set.range d) G) :
    ∃ F : (Fin k → M) → (Fin a → M) → (Fin b → M), D.JDef S F ∧ F d = G := by
  classical
  have hgr : D.TKDef (S ∪ Set.range d) {v : Fin a ⊕ Fin b → M | v ∘ Sum.inr = G (v ∘ Sum.inl)} :=
    hG
  obtain ⟨Z, hZ, hZd⟩ := exists_family_of_tkDef d hgr
  let U : (Fin k → M) → (Fin a → M) → (Fin b → M) → Prop :=
    fun d' y z => (Sum.elim d' (Sum.elim y z) : Fin k ⊕ (Fin a ⊕ Fin b) → M) ∈ Z
  let F : (Fin k → M) → (Fin a → M) → (Fin b → M) := fun d' y =>
    if h : ∃ z, ∀ z', U d' y z' ↔ z' = z then h.choose else 0
  have hF : ∀ d' y, (∃ z, ∀ z', U d' y z' ↔ z' = z) → ∀ z, (z = F d' y ↔ U d' y z) := by
    intro d' y h z
    simp only [F, dif_pos h]
    exact ((h.choose_spec z).symm)
  have hF' : ∀ d' y, ¬(∃ z, ∀ z', U d' y z' ↔ z' = z) → F d' y = 0 := by
    intro d' y h
    simp only [F, dif_neg h]
  refine ⟨F, ?_, ?_⟩
  · -- the graph of the joint map
    let e : Fin k ⊕ (Fin a ⊕ Fin b) → (Fin k ⊕ Fin a) ⊕ Fin b :=
      Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun j => Sum.inl (Sum.inr j)) Sum.inr)
    have hU : D.TKDef S {w : (Fin k ⊕ Fin a) ⊕ Fin b → M |
        U (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) (w ∘ Sum.inr)} := by
      refine (hZ.preimage_comp e).congr ?_
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, U]
      apply iff_of_eq; congr 1
      funext q; rcases q with i | j | j <;> rfl
    have hE : D.TKDef S {v : Fin k ⊕ Fin a → M |
        ∃ z, ∀ z', U (v ∘ Sum.inl) (v ∘ Sum.inr) z' ↔ z' = z} := by
      refine tkDef_exists (R := fun v (z : Fin b → M) =>
        ∀ z', U (v ∘ Sum.inl) (v ∘ Sum.inr) z' ↔ z' = z) ?_
      refine tkDef_forall (R := fun (u : (Fin k ⊕ Fin a) ⊕ Fin b → M) (z' : Fin b → M) =>
        U (u ∘ Sum.inl ∘ Sum.inl) (u ∘ Sum.inl ∘ Sum.inr) z' ↔ z' = u ∘ Sum.inr) ?_
      let e' : Fin k ⊕ (Fin a ⊕ Fin b) → ((Fin k ⊕ Fin a) ⊕ Fin b) ⊕ Fin b :=
        Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
          (Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j))) Sum.inr)
      have h1 : D.TKDef S {t : ((Fin k ⊕ Fin a) ⊕ Fin b) ⊕ Fin b → M |
          U (t ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) (t ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr) (t ∘ Sum.inr)} := by
        refine (hZ.preimage_comp e').congr ?_
        ext t
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, U]
        apply iff_of_eq; congr 1
        funext q; rcases q with i | j | j <;> rfl
      have h2 : D.TKDef S {t : ((Fin k ⊕ Fin a) ⊕ Fin b) ⊕ Fin b → M |
          t ∘ Sum.inr = t ∘ Sum.inl ∘ Sum.inr} :=
        tkDef_eqV (tkFunV_comp_map _) (tkFunV_comp_map _)
      refine ((h1.imp h2).inter (h2.imp h1)).congr ?_
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.comp_def]
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    have hz0 : D.TKDef S {w : (Fin k ⊕ Fin a) ⊕ Fin b → M | w ∘ Sum.inr = fun _ => 0} :=
      tkDef_eqV (tkFunV_comp_map _) (tkFunV_of_coords fun _ => tkFun1_const hS0)
    have hEw := hE.preimage_comp (Sum.inl : Fin k ⊕ Fin a → (Fin k ⊕ Fin a) ⊕ Fin b)
    show D.TKDef S {w : (Fin k ⊕ Fin a) ⊕ Fin b → M |
      w ∘ Sum.inr = F ((w ∘ Sum.inl) ∘ Sum.inl) ((w ∘ Sum.inl) ∘ Sum.inr)}
    refine ((hEw.inter hU).union (hEw.compl.inter hz0)).congr ?_
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    by_cases h : ∃ z, ∀ z', U (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr) z' ↔ z' = z
    · have := hF _ _ h (w ∘ Sum.inr)
      simp only [Function.comp_assoc] at this ⊢
      constructor
      · rintro (⟨-, hu⟩ | ⟨hn, -⟩)
        · exact this.mpr hu
        · exact absurd h hn
      · intro hw; exact Or.inl ⟨h, this.mp hw⟩
    · have := hF' _ _ h
      simp only [Function.comp_assoc] at this ⊢
      constructor
      · rintro (⟨hh, -⟩ | ⟨-, hz⟩)
        · exact absurd hh h
        · rw [this]; exact hz
      · intro hw; exact Or.inr ⟨h, by rw [hw, this]; rfl⟩
  · funext y
    have hUd : ∀ z, U d y z ↔ z = G y := by
      intro z
      have h1 : (Sum.elim y z : Fin a ⊕ Fin b → M) ∈ fib Z d ↔ (Sum.elim y z : Fin a ⊕ Fin b → M) ∈
          {v : Fin a ⊕ Fin b → M | v ∘ Sum.inr = G (v ∘ Sum.inl)} := by rw [hZd]
      exact h1
    have h : ∃ z, ∀ z', U d y z' ↔ z' = z := ⟨G y, hUd⟩
    exact ((hF d y h (G y)).mpr ((hUd (G y)).mpr rfl)).symm

/-! ### Chains in families -/

/-- A chain of maps in families over a parameter in `M^k`, on sets with `n` `VF`-coordinates,
from `KΔ`-arity `m` to `m'`, with the targeted coordinate of each step. -/
inductive FChain (M : Type u) (k n : ℕ) : ℕ → ℕ → Type u
  | nil (m : ℕ) : FChain M k n m m
  | cons {m m₁ m' : ℕ} (i : Fin n) (F : (Fin k → M) → (Fin (n + m) → M) → (Fin (n + m₁) → M))
      (rest : FChain M k n m₁ m') : FChain M k n m m'

namespace FChain

variable {k n : ℕ}

variable (D) in
/-- All the families of the chain are jointly `S`-definable. -/
def Def (S : Set M) : ∀ {m m' : ℕ}, FChain M k n m m' → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ F rest => D.JDef S F ∧ Def S rest

/-- The composite of the chain at the parameter `d`. -/
def comp (d : Fin k → M) : ∀ {m m' : ℕ}, FChain M k n m m' → (Fin (n + m) → M) → (Fin (n + m') → M)
  | _, _, .nil _ => id
  | _, _, .cons _ F rest => fun x => comp d rest (F d x)

variable (D) in
/-- At the parameter `d`, the chain is a chain of relatively unary bijections on `X`. -/
def Valid (d : Fin k → M) : ∀ {m m' : ℕ}, FChain M k n m m' → Set (Fin (n + m) → M) → Prop
  | _, _, .nil _, _ => True
  | _, _, @FChain.cons _ _ _ m m₂ _ i F rest, X =>
    Set.InjOn (F d) X ∧
    (∀ x ∈ X, ∀ j, j ≠ i → F d x (Fin.castAdd m₂ j) = x (Fin.castAdd m j)) ∧
    (∀ x ∈ X, ∀ l, F d x (Fin.natAdd n l) ∈ D.KΔ) ∧ Valid d rest (F d '' X)

theorem Def.mono {S' : Set M} (h : S ⊆ S') : ∀ {m m' : ℕ} {c : FChain M k n m m'},
    c.Def D S → c.Def D S'
  | _, _, .nil _, _ => trivial
  | _, _, .cons _ _ rest, hc => ⟨hc.1.mono h, Def.mono h (c := rest) hc.2⟩

/-- At a parameter, a valid chain is a chain of relatively unary bijections. -/
theorem toRUChain (d : Fin k → M) : ∀ {m m' : ℕ} (c : FChain M k n m m'), c.Def D S →
    ∀ {X : Set (Fin (n + m) → M)}, D.TKDef (S ∪ Set.range d) X → D.KTail X → c.Valid D d X →
      RUChainV D (S ∪ Set.range d) n m m' X (c.comp d '' X) (c.comp d)
  | _, _, .nil m, _, X, _, _, _ => by
    have := RUChainV.nil (D := D) (S := S ∪ Set.range d) (n := n) X
    simpa [comp] using this
  | _, _, @FChain.cons _ _ _ m m₁ m' i F rest, hc, X, hX, hK, hv => by
    have hFd := hc.1.at d
    have hB : D.TKDef (S ∪ Set.range d) (F d '' X) := tkDef_image hX hFd
    have hKB : D.KTail (F d '' X) := by
      rintro a z ⟨x, hx, hxe⟩ l
      have := hv.2.2.1 x hx l
      rwa [hxe, Fin.append_right] at this
    have hG : D.RelUnaryV (S ∪ Set.range d) i X (F d '' X) (F d) :=
      ⟨hX, hB, hK, hKB, hFd, hv.1.bijOn_image, hv.2.1⟩
    have h2 := toRUChain d rest hc.2 hB hKB hv.2.2.2
    have := RUChainV.cons hG h2
    rw [Set.image_image] at this
    exact this

/-- A chain of relatively unary bijections over `S ∪ range d` is a valid chain in families at
`d`. -/
theorem ofRUChain (hS0 : (0 : M) ∈ S) (d : Fin k → M) {m m' : ℕ}
    {X : Set (Fin (n + m) → M)} {Y : Set (Fin (n + m') → M)}
    {G : (Fin (n + m) → M) → (Fin (n + m') → M)}
    (hch : RUChainV D (S ∪ Set.range d) n m m' X Y G) :
    ∃ c : FChain M k n m m', c.Def D S ∧ c.Valid D d X ∧ ∀ x ∈ X, c.comp d x = G x := by
  induction hch with
  | nil A => exact ⟨.nil _, trivial, trivial, fun x _ => rfl⟩
  | @cons m m₁ m₂ A B C i G₁ F₁ hG _ ih =>
    obtain ⟨c', hc'D, hc'V, hc'c⟩ := ih
    obtain ⟨F, hFD, hFd⟩ := exists_funFamily hS0 d hG.tkFunV
    refine ⟨.cons i F c', ⟨hFD, hc'D⟩, ⟨?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [hFd]; exact hG.bij.injOn
    · intro x hx j hj; rw [hFd]; exact hG.unary x hx j hj
    · intro x hx l; rw [hFd]; exact tail_mem_KΔ' hG.tailB (hG.bij.mapsTo hx) l
    · rw [hFd, hG.bij.image_eq]; exact hc'V
    · show c'.comp d (F d x) = F₁ (G₁ x)
      rw [hFd]; exact hc'c _ (hG.bij.mapsTo hx)

end FChain

/-! ### Definability in the parameter -/

/-- The family of images `F d '' X_d`. -/
def imgFam {k a b : ℕ} (F : (Fin k → M) → (Fin a → M) → (Fin b → M))
    (X : Set (Fin k ⊕ Fin a → M)) : Set (Fin k ⊕ Fin b → M) :=
  {v | ∃ x, Sum.elim (v ∘ Sum.inl) x ∈ X ∧ v ∘ Sum.inr = F (v ∘ Sum.inl) x}

theorem fib_imgFam {k a b : ℕ} (F : (Fin k → M) → (Fin a → M) → (Fin b → M))
    (X : Set (Fin k ⊕ Fin a → M)) (d : Fin k → M) : fib (imgFam F X) d = F d '' fib X d := by
  ext y
  simp only [fib, imgFam, Set.mem_ofPred_eq, Set.mem_image, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩

theorem tkDef_imgFam {k a b : ℕ} {F : (Fin k → M) → (Fin a → M) → (Fin b → M)}
    (hF : D.JDef S F) {X : Set (Fin k ⊕ Fin a → M)} (hX : D.TKDef S X) :
    D.TKDef S (imgFam F X) := by
  let e : Fin k ⊕ Fin a → (Fin k ⊕ Fin b) ⊕ Fin a := Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr
  refine tkDef_exists (R := fun (v : Fin k ⊕ Fin b → M) (x : Fin a → M) =>
    Sum.elim (v ∘ Sum.inl) x ∈ X ∧ v ∘ Sum.inr = F (v ∘ Sum.inl) x) ?_
  have h1 := hX.preimage_comp e
  have h2 : D.TKDef S {t : (Fin k ⊕ Fin b) ⊕ Fin a → M |
      t ∘ Sum.inl ∘ Sum.inr = F ((t ∘ e) ∘ Sum.inl) ((t ∘ e) ∘ Sum.inr)} :=
    tkDef_eqV (tkFunV_comp_map _) ((tkFunV_comp_map (D := D) (P := S) e).comp hF)
  refine (h1.inter h2).congr ?_
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  apply and_congr
  · apply iff_of_eq; congr 1
    funext q; rcases q with i | j <;> rfl
  · rfl

namespace FChain

variable {k n : ℕ}

theorem jdef_comp : ∀ {m m' : ℕ} (c : FChain M k n m m'), c.Def D S →
    D.JDef S fun d => c.comp d
  | _, _, .nil _, _ => tkFunV_comp_map Sum.inr
  | _, _, @FChain.cons _ _ _ m m₁ _ i F rest, hc => by
    have hΦ : D.TKFunV S fun v : Fin k ⊕ Fin (n + m) → M =>
        (Sum.elim (v ∘ Sum.inl) (F (v ∘ Sum.inl) (v ∘ Sum.inr)) : Fin k ⊕ Fin (n + m₁) → M) := by
      refine tkFunV_of_coords fun z => ?_
      rcases z with i | j
      · exact tkFun1_var (Sum.inl i)
      · exact hc.1.coord j
    exact hΦ.comp (jdef_comp rest hc.2)

theorem tkDef_valid : ∀ {m m' : ℕ} (c : FChain M k n m m'), c.Def D S →
    ∀ {X : Set (Fin k ⊕ Fin (n + m) → M)}, D.TKDef S X →
      D.TKDef S {d | c.Valid D d (fib X d)}
  | _, _, .nil _, _, X, _ => tkDef_univ.congr (by ext; simp [Valid])
  | _, _, @FChain.cons _ _ _ m m₁ _ i F rest, hc, X, hX => by
    -- injectivity
    let e1 : Fin k ⊕ Fin (n + m) → Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) :=
      Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))
    let e2 : Fin k ⊕ Fin (n + m) → Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) :=
      Sum.elim Sum.inl (fun j => Sum.inr (Sum.inr j))
    have hInj : D.TKDef S {d : Fin k → M | Set.InjOn (F d) (fib X d)} := by
      have hA1 := hX.preimage_comp e1
      have hA2 := hX.preimage_comp e2
      have hA3 : D.TKDef S {t : Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) → M |
          F ((t ∘ e1) ∘ Sum.inl) ((t ∘ e1) ∘ Sum.inr) =
            F ((t ∘ e2) ∘ Sum.inl) ((t ∘ e2) ∘ Sum.inr)} :=
        tkDef_eqV ((tkFunV_comp_map (D := D) (P := S) e1).comp hc.1)
          ((tkFunV_comp_map (D := D) (P := S) e2).comp hc.1)
      have hA4 : D.TKDef S {t : Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) → M |
          t ∘ Sum.inr ∘ Sum.inl = t ∘ Sum.inr ∘ Sum.inr} :=
        tkDef_eqV (tkFunV_comp_map _) (tkFunV_comp_map _)
      have he1 : ∀ t : Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) → M,
          t ∘ e1 = Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inl) := fun t => by
        funext q; rcases q with i | j <;> rfl
      have he2 : ∀ t : Fin k ⊕ (Fin (n + m) ⊕ Fin (n + m)) → M,
          t ∘ e2 = Sum.elim (t ∘ Sum.inl) (t ∘ Sum.inr ∘ Sum.inr) := fun t => by
        funext q; rcases q with i | j <;> rfl
      have hall := tkDef_forall (D := D) (P := S)
        (R := fun (d : Fin k → M) (w : Fin (n + m) ⊕ Fin (n + m) → M) =>
          Sum.elim d (w ∘ Sum.inl) ∈ X → Sum.elim d (w ∘ Sum.inr) ∈ X →
            F d (w ∘ Sum.inl) = F d (w ∘ Sum.inr) → w ∘ Sum.inl = w ∘ Sum.inr)
        ((hA1.imp (hA2.imp (hA3.imp hA4))).congr (by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, he1, he2, Sum.elim_comp_inl,
            Sum.elim_comp_inr, Function.comp_assoc]))
      refine hall.congr ?_
      ext d
      simp only [Set.mem_ofPred_eq, Set.InjOn, fib]
      constructor
      · intro h x hx y hy hxy
        exact h (Sum.elim x y) hx hy hxy
      · intro h w h1 h2 h3
        exact h h1 h2 h3
    -- the other coordinates are kept
    have hUn : D.TKDef S {d : Fin k → M | ∀ x ∈ fib X d, ∀ j, j ≠ i →
        F d x (Fin.castAdd m₁ j) = x (Fin.castAdd m j)} := by
      have hJ : D.TKDef S {t : Fin k ⊕ Fin (n + m) → M | ∀ j, j ≠ i →
          F (t ∘ Sum.inl) (t ∘ Sum.inr) (Fin.castAdd m₁ j) = t (Sum.inr (Fin.castAdd m j))} := by
        refine (tkDef_iInter (X := fun j : Fin n => {t : Fin k ⊕ Fin (n + m) → M | j ≠ i →
          F (t ∘ Sum.inl) (t ∘ Sum.inr) (Fin.castAdd m₁ j) = t (Sum.inr (Fin.castAdd m j))})
          fun j => ?_).congr (by ext; simp only [Set.mem_iInter, Set.mem_ofPred_eq])
        by_cases hj : j = i
        · exact tkDef_univ.congr (by ext; simp [hj])
        · exact (tkDef_eq (hc.1.coord (Fin.castAdd m₁ j))
            (tkFun1_var (Sum.inr (Fin.castAdd m j)))).congr (by ext; simp [hj])
      have hall := tkDef_forall (D := D) (P := S)
        (R := fun (d : Fin k → M) (x : Fin (n + m) → M) => Sum.elim d x ∈ X →
          ∀ j, j ≠ i → F d x (Fin.castAdd m₁ j) = x (Fin.castAdd m j))
        ((hX.imp hJ).congr (by
          ext t
          simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl_inr]
          exact Iff.rfl))
      exact hall.congr (by ext d; simp only [Set.mem_ofPred_eq, fib])
    -- the `KΔ`-coordinates
    have hKD : D.TKDef S {d : Fin k → M | ∀ x ∈ fib X d, ∀ l, F d x (Fin.natAdd n l) ∈ D.KΔ} := by
      have hL : D.TKDef S {t : Fin k ⊕ Fin (n + m) → M | ∀ l,
          F (t ∘ Sum.inl) (t ∘ Sum.inr) (Fin.natAdd n l) ∈ D.KΔ} :=
        (tkDef_iInter (X := fun l => {t : Fin k ⊕ Fin (n + m) → M |
          F (t ∘ Sum.inl) (t ∘ Sum.inr) (Fin.natAdd n l) ∈ D.KΔ})
          fun l => tkDef_mem_KΔ (hc.1.coord (Fin.natAdd n l))).congr
          (by ext; simp only [Set.mem_iInter, Set.mem_ofPred_eq])
      have hall := tkDef_forall (D := D) (P := S)
        (R := fun (d : Fin k → M) (x : Fin (n + m) → M) => Sum.elim d x ∈ X →
          ∀ l, F d x (Fin.natAdd n l) ∈ D.KΔ)
        ((hX.imp hL).congr (by
          ext t
          simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl_inr]))
      exact hall.congr (by ext d; simp only [Set.mem_ofPred_eq, fib])
    have hR := tkDef_valid rest hc.2 (tkDef_imgFam hc.1 hX)
    refine (hInj.inter (hUn.inter (hKD.inter hR))).congr ?_
    ext d
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, fib_imgFam]
    rfl

end FChain

end TKVFModel

end PseudoExp.Section2
