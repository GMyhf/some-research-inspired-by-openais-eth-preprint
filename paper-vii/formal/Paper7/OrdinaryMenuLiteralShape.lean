import Paper7.OrdinaryMenuLiteralGraph
import Paper7.AlgebraPermissionFormula

/-! The layout chooser sees the same ordered endpoints after a change of
unit signs. The occurrence ordinal is the ordinal in the three-column
scan with unoccupied positions removed. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
open CircuitEncoding.Code CNFCloning NativePhysicalSlots NativeDfsControl
open NativeValueOracle NativeGraphLabels
open scoped Classical

def table (p : Formula) : List (List ℕ) :=
  p.F.map (fun row => row.map (fun v => v.1.val))

def rowAt (t : List (List ℕ)) (i : ℕ) : List ℕ := (t[i]?).getD []

def retained (t : List (List ℕ)) : List ℕ :=
  (List.range (t.length * 3)).filter (fun k => decide (k % 3 < (rowAt t (k / 3)).length))

private theorem row_eq (p : Formula) (i : Fin p.m) :
    rowAt (table p) i.val = (p.F[i]).map (fun v => v.1.val) := by
  simp only [rowAt, table, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    Option.map_some, Option.getD_some]
  rfl

private theorem map_filter {α β : Type} (xs : List α) (f : α → β)
    (a : α → Bool) (b : β → Bool) (h : ∀ x, a x = b (f x)) :
    (xs.filter a).map f = (xs.map f).filter b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.map_cons, List.filter_cons, ← h x]
    cases a x <;> simp [ih]

theorem selected (p : Formula) : (slots (mask p)).map Fin.val = retained (table p) := by
  let keep := fun k : ℕ => decide (k % 3 < (rowAt (table p) (k / 3)).length)
  have same (j : Fin (p.m * 3)) : mask p j = keep j.val := by
    let i := ((scan p).name j).1
    change decide (((scan p).name j).2.val < p.F[i].length) =
      decide (((scan p).name j).2.val < (rowAt (table p) i.val).length)
    rw [row_eq, List.length_map]
  rw [slots, map_filter _ _ _ keep same, List.map_coe_finRange]
  change (List.range (p.m * 3)).filter keep = (List.range ((table p).length * 3)).filter keep
  rw [show (table p).length = p.m from List.length_map _]

theorem kept_length (p : Formula) : length_ p = (retained (table p)).length := by
  have h := congrArg List.length (selected p)
  simpa only [List.length_map] using h

def pointAt (t : List (List ℕ)) (j : ℕ) : ℕ := ((retained t)[j]?).getD 0

private theorem mapped {α β:Type} (xs:List α) (i:Fin xs.length) (f:α→β) (d:β):
    (Option.map f xs[i.val]?).getD d=f (xs.get i):=by
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

theorem point_at (q : Pointer) : pointAt (table q.1) q.2.val = (physical q).val := by
  rw [pointAt, ← selected, List.getElem?_map]
  exact mapped (slots (mask q.1)) q.2 Fin.val 0

theorem grid_at (q : Pointer) :
    (pos q).1.val = pointAt (table q.1) q.2.val / 3 ∧
      (pos q).2.val = pointAt (table q.1) q.2.val % 3 := by
  rw [point_at]
  exact ⟨rfl, rfl⟩

def variableAt (t : List (List ℕ)) (k : ℕ) : ℕ :=
  ((rowAt t (k / 3))[k % 3]?).getD 0

theorem owner_at (q : Pointer) :
    variableAt (table q.1) (pointAt (table q.1) q.2.val) =
      (owner q.1.F (pos q)).val := by
  rw [variableAt, ← (grid_at q).1, ← (grid_at q).2, row_eq, List.getElem?_map]
  exact mapped (q.1.F[(pos q).1]) (pos q).2 (fun v=>v.1.val) 0

def leftNumber (n : ℕ) (t : List (List ℕ)) (j : ℕ) : ℕ :=
  let k := pointAt t (j / 2)
  if j % 2 = 0 then variableAt t k else n + k / 3

theorem left_ (p : Formula) (e : Fin (M0 p)) :
    (left p e).val = leftNumber p.n (table p) e.val := by
  let q := lookupLit (⟨p, e⟩ : End)
  let j : Fin 2 := (finProdFinEquiv.symm e).2
  have address (i : Fin 2) :
      (finSumFinEquiv (SourceFormula.sideOwner p.F (pos q, finTwoEquiv i))).val =
        (if i.val = 0 then (owner p.F (pos q)).val else p.n + (pos q).1.val) := by
    fin_cases i <;> rfl
  change (finSumFinEquiv (SourceFormula.sideOwner p.F (pos q, finTwoEquiv j))).val =
    (if j.val = 0 then variableAt (table p) (pointAt (table p) q.2.val)
      else p.n + pointAt (table p) q.2.val / 3)
  rw [address]
  by_cases h:j.val=0
  · simpa only [if_pos h] using (owner_at q).symm
  · simpa only [if_neg h] using congrArg (fun n:ℕ=>p.n+n) (grid_at q).1

private theorem extGraphs (g h : LabelFiles.Graph) (he : g.E = h.E)
    (hv : g.V = h.V) (hb : g.B = h.B) (ha : g.a = h.a)
    (hx : ∀ (i : Fin g.E) (j : Fin h.E), i.val = j.val → (g.x i).val = (h.x j).val)
    (hy : ∀ (i : Fin g.E) (j : Fin h.E), i.val = j.val → (g.y i).val = (h.y j).val) : g = h := by
  cases g with
  | mk e v b a x y fits =>
    cases h with
    | mk e' v' b' a' x' y' fits' =>
      dsimp only at he hv hb ha hx hy
      subst e'; subst v'; subst b'; subst a'
      have ex : x = x' := funext (fun i => Fin.ext (hx i i rfl))
      have ey : y = y' := funext (fun i => Fin.ext (hy i i rfl))
      cases ex; cases ey; rfl

theorem graph (p q : Formula) (hn : p.n = q.n) (h : table p = table q) : old p = old q := by
  have hm : p.m = q.m := by simpa only [table, List.length_map] using congrArg List.length h
  have hl : length_ p = length_ q := by rw [kept_length p, kept_length q, h]
  have hs : s0 p = s0 q := by unfold s0; rw [hn, hm]
  apply extGraphs
  · change length_ p * 2 = length_ q * 2; rw [hl]
  · exact hs
  · exact hl
  · change ar p = ar q; unfold ar lam; rw [hs, hl]
  · intro i j hij; change (left p i).val = (left q j).val
    rw [left_, left_, hn, h, hij]
  · intro i j hij
    change (right p i).val = (right q j).val
    rw [right_ (⟨p, i⟩ : End), right_ (⟨q, j⟩ : End)]
    exact congrArg (fun x : ℕ => x / 2) hij

theorem unsigned {n : ℕ} (F G : DefinitionalCNF.CNF (Fin n))
    (hf : ∀ c ∈ F, c.length ≤ 3) (hg : ∀ c ∈ G, c.length ≤ 3)
    (h : OrdinaryPermissions.incidences F = OrdinaryPermissions.incidences G) :
    old ⟨n, F, hf⟩ = old ⟨n, G, hg⟩ := by
  apply graph ⟨n,F,hf⟩ ⟨n,G,hg⟩ rfl
  have eq_ := congrArg (List.map (List.map Fin.val)) h
  simpa only [table, OrdinaryPermissions.incidences, List.map_map, Function.comp_def] using eq_

def chosen (g : LabelFiles.Graph) : List ℕ := List.ofFn g.tag
def image (g : LabelFiles.Graph) : Files.Word := List.ofFn (fun i : Fin g.capacity => g.ram i.val)

theorem directory (p q : Formula) (hn : p.n = q.n) (h : table p = table q) :
    (old p).raw = (old q).raw ∧ (old p).measured = (old q).measured ∧
      image (old p) = image (old q) ∧ chosen (old p) = chosen (old q) := by
  have eq_ := graph p q hn h
  exact ⟨congrArg LabelFiles.Graph.raw eq_, congrArg LabelFiles.Graph.measured eq_,
    congrArg image eq_, congrArg chosen eq_⟩

end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Shape.unsigned
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Shape.directory
