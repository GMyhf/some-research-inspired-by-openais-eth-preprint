import SharpFlowerStreamChoice
import SharpSparseStack

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.SparseDfs

structure RuntimeFrame (vars k : ℕ) where
  fuel : ℕ
  bitmap : Word
  size_eq : bitmap.length=(2*vars+1)^k

namespace RuntimeFrame
variable {vars k : ℕ}
def word (a : RuntimeFrame vars k) := childFrame a.fuel a.bitmap
def stackWord : List (RuntimeFrame vars k) → Word
  | [] => []
  | a :: tail => pair a.word (stackWord tail)

inductive Step : List (RuntimeFrame vars k) → List (RuntimeFrame vars k) → Prop
  | pop (a : RuntimeFrame vars k) (tail) : Step (a::tail) tail
  | fork {a l r : RuntimeFrame vars k} {tail}
      (more : l.fuel+1=a.fuel) (equal : r.fuel=l.fuel) : Step (a::tail) (l::r::tail)

private theorem pair_length (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem frame_length (a : RuntimeFrame vars k) : a.word.length = 2*a.fuel+(2*vars+1)^k+1 := by
  simp [word,childFrame,pair_length,tally,a.size_eq]

theorem Step.fuel {xs ys : List (RuntimeFrame vars k)} (step : Step xs ys) (D : ℕ)
    (ok : LegalFuel D (xs.map RuntimeFrame.fuel)) : LegalFuel D (ys.map RuntimeFrame.fuel) := by
  cases step with
  | pop a tail => exact pop_fuel _ _ _ ok
  | @fork a l r tail more equal =>
    change LegalFuel D (a.fuel::tail.map RuntimeFrame.fuel) at ok
    rw [←more] at ok
    simpa only [List.map_cons,equal] using push_fuel D l.fuel (tail.map RuntimeFrame.fuel) ok

theorem stack_length (xs : List (RuntimeFrame vars k)) (D : ℕ)
    (each : ∀ a∈xs, a.fuel≤D) :
    (stackWord xs).length≤xs.length*(2*(2*D+(2*vars+1)^k+1)+1) := by
  induction xs with
  | nil => simp [stackWord]
  | cons a tail ih =>
    let C := 2*D+(2*vars+1)^k+1
    have q : (stackWord tail).length ≤ tail.length*(2*C+1) :=
      ih (fun b hb=>each b (List.mem_cons_of_mem _ hb))
    have h := each a (by simp)
    have local_ : a.word.length ≤ C := by
      rw [frame_length]
      dsimp [C]
      omega
    change (pair a.word (stackWord tail)).length ≤ (a::tail).length*(2*C+1)
    calc
      _ = 2*a.word.length+(stackWord tail).length+1 := pair_length _ _
      _ ≤ 2*C+tail.length*(2*C+1)+1 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ local_) q) _
      _ = _ := by simp only [List.length_cons]; ring
/-- All-prefix size of the actual stack/count ABI. Fuel is stored per
frame (not a function of an abstract or potentially equal ghost subtree). -/
theorem live_bound (states : ℕ→List (RuntimeFrame vars k)) (D steps : ℕ)
    (h : Word) (w : ℕ) (value : ℕ→ℕ)
    (start : LegalFuel D ((states 0).map RuntimeFrame.fuel))
    (event : ∀ j<steps, Step (states j) (states (j+1))) :
    ∀ j≤steps,(stateFile h (stackWord (states j)) (mask w (value j))).length
      ≤ 2*h.length+2*(D+2)*(2*(2*D+(2*vars+1)^k+1)+1)+w+2 := by
  have inv (j : ℕ) (fit : j≤steps) : LegalFuel D ((states j).map RuntimeFrame.fuel) := by
    induction j with
    | zero => exact start
    | succ j ih => exact (event j (by omega)).fuel _ (ih (by omega))
  intro j hj
  have ok := inv j hj
  have cap := fuel_stack_bound D _ ok
  rw [List.length_map] at cap
  have len := (stack_length (states j) D (fun a ha=>ok.2.2 _ (List.mem_map.mpr ⟨a,ha,rfl⟩))).trans
    (Nat.mul_le_mul_right _ cap)
  simp only [stateFile,pair_length,size]
  rw [Nat.mul_assoc 2 (D+2)]
  omega

end RuntimeFrame

namespace StreamFork
variable {k : ℕ}

def leftFrame (x : StreamFork k) : RuntimeFrame x.raw.data.request.vars k :=
  ⟨x.raw.childExport.fuel,x.raw.childExport.a.vector,x.raw.childExport.a.len⟩

def rightFrame (x : StreamFork k) : RuntimeFrame x.raw.data.request.vars k :=
  ⟨x.raw.childExport.fuel,x.raw.childExport.b.vector,x.raw.childExport.b.len⟩

/-- Directly use the two physically produced frames, not a height/fuel
function on abstract subtree identities. -/
theorem actual_frame_step (x : StreamFork k)
    (current : RuntimeFrame x.raw.data.request.vars k)
    (tail : List (RuntimeFrame x.raw.data.request.vars k))
    (fuel : current.fuel=x.raw.w.fuel)
    (preserved : x.rest=RuntimeFrame.stackWord tail) :
    RuntimeFrame.Step (current::tail) (x.leftFrame::x.rightFrame::tail) ∧
      x.event.output = false::stateFile x.event.static
        (RuntimeFrame.stackWord (x.leftFrame::x.rightFrame::tail)) x.total := by
  refine ⟨RuntimeFrame.Step.fork (by simpa only [fuel] using x.raw.fuel_exact.1) rfl,?_⟩
  change false::stateFile x.event.static (pair x.leftFrame.word (pair x.rightFrame.word x.rest)) x.total=_
  rw [preserved]
  rfl
end StreamFork

#print axioms RuntimeFrame.live_bound
#print axioms StreamFork.actual_frame_step

variable {V : Type} {vars k : ℕ}
abbrev RuntimeNode (V : Type) (vars k : ℕ) := RuntimeFrame vars k × SparseTree V

namespace RuntimeNode
variable (h : Word) (w : ℕ)

def file (s : List (RuntimeNode V vars k) × ℕ) : Word :=
  stateFile h (RuntimeFrame.stackWord (s.1.map Prod.fst)) (mask w s.2)

def branchWire (l r : RuntimeFrame vars k) (tail : List (RuntimeNode V vars k))
    (s : ℕ) : BranchEvent :=
  ⟨l.word,r.word,h,RuntimeFrame.stackWord (tail.map Prod.fst),mask w s⟩

def leafWire (a : RuntimeFrame vars k) (tail : List (RuntimeNode V vars k))
    (s value : ℕ) : LeafEvent :=
  ⟨pair h a.bitmap,h,RuntimeFrame.stackWord (tail.map Prod.fst),⟨w,s,value⟩⟩

/-- The event relation tracks only a logical proof alongside actual wire occurrences;
neither ghost subtrees nor completed history appear in file. -/
inductive Linked (cost : Paper7.MainSparse.Form V → ℕ) :
    List (RuntimeNode V vars k) × ℕ → List (RuntimeNode V vars k) × ℕ → Event → Prop
  | fork (a l r : RuntimeFrame vars k) (L R : SparseTree V)
      (tail : List (RuntimeNode V vars k)) (s : ℕ)
      (left : l.fuel+1=a.fuel) (right : r.fuel=l.fuel) :
    Linked cost ((a,.branch L R)::tail,s) ((l,L)::(r,R)::tail,s)
      (.inl (branchWire h w l r tail s))
  | pop (a : RuntimeFrame vars k) (F : Paper7.MainSparse.Form V)
      (tail : List (RuntimeNode V vars k)) (s : ℕ) :
    Linked cost ((a,.leaf F)::tail,s) (tail,s+cost F) (.inr (leafWire h w a tail s (cost F)))

theorem Linked.logical {cost : Paper7.MainSparse.Form V→ℕ}
    {x y : List (RuntimeNode V vars k)×ℕ} {e : Event}
    (r : Linked h w cost x y e) :
    LogicalStep cost (x.1.map Prod.snd,x.2) (y.1.map Prod.snd,y.2) := by
  cases r with
  | fork a l r L R tail s => exact LogicalStep.fork L R (tail.map Prod.snd) s
  | pop a F tail s => exact LogicalStep.pop F (tail.map Prod.snd) s

theorem Linked.fuel {cost : Paper7.MainSparse.Form V→ℕ}
    {x y : List (RuntimeNode V vars k)×ℕ} {e : Event}
    (r : Linked h w cost x y e) : RuntimeFrame.Step (x.1.map Prod.fst) (y.1.map Prod.fst) := by
  cases r with
  | fork a l r L R tail s left right => exact RuntimeFrame.Step.fork left right
  | pop a F tail s => exact RuntimeFrame.Step.pop a (tail.map Prod.fst)

theorem Linked.result {cost : Paper7.MainSparse.Form V→ℕ}
    {x y : List (RuntimeNode V vars k)×ℕ} {e : Event}
    (r : Linked h w cost x y e) : e.result = y.1.isEmpty :: file h w y := by
  cases r with
  | fork => rfl
  | pop a F tail s =>
    have check : decide ((RuntimeFrame.stackWord (tail.map Prod.fst)).length=0) = tail.isEmpty := by
      cases tail with
      | nil => rfl
      | cons q qs =>
        simp only [List.map_cons,RuntimeFrame.stackWord,RuntimeFrame.pair_length,List.isEmpty_cons]
        exact decide_eq_false (by omega)
    simp only [Event.result,Sum.elim_inr,leafWire,LeafEvent.output,file,check]
    rw [show mask w ((s+cost F)%2^w)=mask w (s+cost F) from Paper7.NativeBinary.low_mod _ _]

#print axioms Linked.logical
#print axioms Linked.fuel
#print axioms Linked.result
end RuntimeNode
end ETHSharpOuter.SparseDfs.Flower





