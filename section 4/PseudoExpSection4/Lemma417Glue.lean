module

public import PseudoExpSection4.Lemma417Cert

/-!
# Gluing chains in families over a tag

Over a definable set `Dj` of parameters, a chain in families that is valid at every `d ∈ Dj`
glues to a single chain of relatively unary bijections: the parameter `d` is carried along as
`KΔ`-coordinates (a tag) appended to the points, `z = (y, d)`.

* `tagOf`, `dropOf`: the tag and the rest of a tagged point.
* `glueSet X Dj`: the points `(y, d)` with `d ∈ Dj` and `y ∈ X_d`.
* `FChain.endFam`: the family of the end sets of a chain.
* `FChain.glue_chain`: the glued chain.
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

section Tag

variable {n m l : ℕ}

/-- The tag of a tagged point. -/
def tagOf (z : Fin (n + (m + l)) → M) : Fin l → M := fun i => z (Fin.natAdd n (Fin.natAdd m i))

/-- The point without its tag. -/
def dropOf (z : Fin (n + (m + l)) → M) : Fin (n + m) → M :=
  Fin.append (fun i => z (Fin.castAdd (m + l) i)) fun j => z (Fin.natAdd n (Fin.castAdd l j))

theorem tagOf_appTail (d : Fin l → M) (y : Fin (n + m) → M) :
    tagOf (appTail (fun _ => d) y) = d := by
  funext i; simp [tagOf, appTail]

theorem dropOf_appTail (d : Fin l → M) (y : Fin (n + m) → M) :
    dropOf (appTail (fun _ => d) y) = y := by
  funext z; refine Fin.addCases (fun i => ?_) (fun j => ?_) z <;> simp [dropOf, appTail]

theorem appTail_tag_drop (z : Fin (n + (m + l)) → M) :
    appTail (fun _ => tagOf z) (dropOf z) = z := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · simp [appTail, dropOf]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [appTail, dropOf, tagOf]

theorem tkFunV_tagOf {P : Set M} : D.TKFunV P (tagOf (n := n) (m := m) (l := l) (M := M)) :=
  tkFunV_comp_map _

theorem tkFunV_dropOf {P : Set M} : D.TKFunV P (dropOf (n := n) (m := m) (l := l) (M := M)) := by
  refine tkFunV_of_coords fun z => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) z
  · simp only [dropOf, Fin.append_left]; exact tkFun1_var _
  · simp only [dropOf, Fin.append_right]; exact tkFun1_var _

theorem tkFunV_tagDrop {P : Set M} : D.TKFunV P fun z : Fin (n + (m + l)) → M =>
    (Sum.elim (tagOf z) (dropOf z) : Fin l ⊕ Fin (n + m) → M) := by
  refine tkFunV_of_coords fun q => ?_
  rcases q with i | j
  · exact tkFun1_var _
  · exact tkFunV_dropOf.coord j

/-- The tagged points `(y, d)` with `d ∈ Dj` and `y ∈ X_d`. -/
def glueSet (X : Set (Fin l ⊕ Fin (n + m) → M)) (Dj : Set (Fin l → M)) :
    Set (Fin (n + (m + l)) → M) :=
  {z | tagOf z ∈ Dj ∧ dropOf z ∈ fib X (tagOf z)}

theorem tkDef_glueSet {X : Set (Fin l ⊕ Fin (n + m) → M)} (hX : D.TKDef S X)
    {Dj : Set (Fin l → M)} (hDj : D.TKDef S Dj) : D.TKDef S (glueSet X Dj) :=
  (tkFunV_tagOf.preimage hDj).inter (tkFunV_tagDrop.preimage hX)

theorem mem_glueSet {X : Set (Fin l ⊕ Fin (n + m) → M)} {Dj : Set (Fin l → M)}
    {d : Fin l → M} {y : Fin (n + m) → M} :
    appTail (fun _ => d) y ∈ glueSet X Dj ↔ d ∈ Dj ∧ y ∈ fib X d := by
  simp only [glueSet, Set.mem_ofPred_eq, tagOf_appTail, dropOf_appTail]

theorem kTail_glueSet {X : Set (Fin l ⊕ Fin (n + m) → M)} {Dj : Set (Fin l → M)}
    (hDK : ∀ d ∈ Dj, ∀ i, d i ∈ D.KΔ)
    (hXK : ∀ d ∈ Dj, ∀ x ∈ fib X d, ∀ j, x (Fin.natAdd n j) ∈ D.KΔ) :
    D.KTail (glueSet X Dj) := by
  intro a c hc j
  have hz : (Fin.append a c : Fin (n + (m + l)) → M) ∈ glueSet X Dj := hc
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have := hXK _ hz.1 _ hz.2 j
    simpa [dropOf] using this
  · have := hDK _ hz.1 j
    simpa [tagOf] using this

/-- One glued step. -/
def glueStep {m₁ : ℕ} (F : (Fin l → M) → (Fin (n + m) → M) → (Fin (n + m₁) → M))
    (z : Fin (n + (m + l)) → M) : Fin (n + (m₁ + l)) → M :=
  appTail (fun _ => tagOf z) (F (tagOf z) (dropOf z))

theorem tkFunV_glueStep {m₁ : ℕ} {F : (Fin l → M) → (Fin (n + m) → M) → (Fin (n + m₁) → M)}
    (hF : D.JDef S F) : D.TKFunV S (glueStep F) := by
  have hFz : D.TKFunV S fun z : Fin (n + (m + l)) → M => F (tagOf z) (dropOf z) :=
    tkFunV_tagDrop.comp hF
  refine tkFunV_of_coords fun q => ?_
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · simp only [glueStep, appTail_castAdd]; exact hFz.coord _
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [glueStep, appTail_natAdd_castAdd]; exact hFz.coord _
    · simp only [glueStep, appTail_natAdd_natAdd]; exact tkFunV_tagOf.coord j

end Tag

namespace FChain

variable {l n : ℕ}

/-- The family of the end sets of the chain. -/
def endFam : ∀ {m m' : ℕ}, FChain M l n m m' → Set (Fin l ⊕ Fin (n + m) → M) →
    Set (Fin l ⊕ Fin (n + m') → M)
  | _, _, .nil _, X => X
  | _, _, .cons _ F rest, X => endFam rest (imgFam F X)

theorem fib_endFam : ∀ {m m' : ℕ} (c : FChain M l n m m') (X : Set (Fin l ⊕ Fin (n + m) → M))
    (d : Fin l → M), fib (c.endFam X) d = c.comp d '' fib X d
  | _, _, .nil _, X, d => (Set.image_id _).symm
  | _, _, .cons _ F rest, X, d => by
    rw [endFam, fib_endFam rest, fib_imgFam, Set.image_image]
    rfl

theorem tkDef_endFam : ∀ {m m' : ℕ} (c : FChain M l n m m'), c.Def D S →
    ∀ {X : Set (Fin l ⊕ Fin (n + m) → M)}, D.TKDef S X → D.TKDef S (c.endFam X)
  | _, _, .nil _, _, _, hX => hX
  | _, _, .cons _ _ rest, hc, _, hX => tkDef_endFam rest hc.2 (tkDef_imgFam hc.1 hX)

/-- The glued composite. -/
def glueMap {m m' : ℕ} (c : FChain M l n m m') (z : Fin (n + (m + l)) → M) :
    Fin (n + (m' + l)) → M :=
  appTail (fun _ => tagOf z) (c.comp (tagOf z) (dropOf z))

/-- **The glued chain**: over `Dj`, a chain in families valid at every `d ∈ Dj` gives a chain
of relatively unary bijections on the tagged points. -/
theorem glue_chain : ∀ {m m' : ℕ} (c : FChain M l n m m'), c.Def D S →
    ∀ {X : Set (Fin l ⊕ Fin (n + m) → M)}, D.TKDef S X → ∀ {Dj : Set (Fin l → M)},
    D.TKDef S Dj → (∀ d ∈ Dj, ∀ i, d i ∈ D.KΔ) →
    (∀ d ∈ Dj, c.Valid D d (fib X d) ∧ ∀ x ∈ fib X d, ∀ j, x (Fin.natAdd n j) ∈ D.KΔ) →
    RUChainV D S n (m + l) (m' + l) (glueSet X Dj) (glueSet (c.endFam X) Dj) c.glueMap
  | _, _, .nil m, _, X, hX, Dj, hDj, hDK, hv => by
    have e : (FChain.nil m : FChain M l n m m).glueMap = id := by
      funext z; exact appTail_tag_drop z
    rw [e]
    exact RUChainV.nil _
  | _, _, @FChain.cons _ _ _ m m₁ m' i F rest, hc, X, hX, Dj, hDj, hDK, hv => by
    have hY : D.TKDef S (imgFam F X) := tkDef_imgFam hc.1 hX
    have hXK : ∀ d ∈ Dj, ∀ x ∈ fib X d, ∀ j, x (Fin.natAdd n j) ∈ D.KΔ :=
      fun d hd => (hv d hd).2
    have hYK : ∀ d ∈ Dj, ∀ y ∈ fib (imgFam F X) d, ∀ j, y (Fin.natAdd n j) ∈ D.KΔ := by
      intro d hd y hy j
      rw [fib_imgFam] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hv d hd).1.2.2.1 x hx j
    have hstep : D.RelUnaryV S i (glueSet X Dj) (glueSet (imgFam F X) Dj) (glueStep F) := by
      refine ⟨tkDef_glueSet hX hDj, tkDef_glueSet hY hDj, kTail_glueSet hDK hXK,
        kTail_glueSet hDK hYK, tkFunV_glueStep hc.1, ⟨fun z hz => ?_, fun z hz z' hz' e => ?_,
        fun w hw => ?_⟩, fun z hz j hj => ?_⟩
      · refine mem_glueSet.mpr ⟨hz.1, ?_⟩
        rw [fib_imgFam]
        exact ⟨_, hz.2, rfl⟩
      · have ht : tagOf z = tagOf z' := by
          have := congrArg tagOf e
          simpa [glueStep, tagOf_appTail] using this
        have hd : dropOf z = dropOf z' := by
          have h1 := congrArg dropOf e
          simp only [glueStep, dropOf_appTail] at h1
          rw [ht] at h1
          exact (hv _ hz'.1).1.1 (ht ▸ hz.2) hz'.2 h1
        rw [← appTail_tag_drop z, ← appTail_tag_drop z', ht, hd]
      · obtain ⟨hwD, hwX⟩ := hw
        rw [fib_imgFam] at hwX
        obtain ⟨y, hy, hye⟩ := hwX
        refine ⟨appTail (fun _ => tagOf w) y, mem_glueSet.mpr ⟨hwD, hy⟩, ?_⟩
        rw [← appTail_tag_drop w]
        simp only [glueStep, tagOf_appTail, dropOf_appTail, hye]
      · have h1 := (hv _ hz.1).1.2.1 _ hz.2 j hj
        simp only [glueStep, appTail_castAdd]
        rw [h1]
        simp [dropOf]
    have hrest := glue_chain rest hc.2 hY hDj hDK (fun d hd => ⟨by
      rw [fib_imgFam]; exact (hv d hd).1.2.2.2, hYK d hd⟩)
    have := RUChainV.cons hstep hrest
    have e : rest.glueMap ∘ glueStep F = (FChain.cons i F rest).glueMap := by
      funext z
      simp only [Function.comp_apply, glueMap, glueStep, tagOf_appTail, dropOf_appTail, comp]
    rw [e] at this
    exact this

end FChain

end TKVFModel

end PseudoExp.Section2
