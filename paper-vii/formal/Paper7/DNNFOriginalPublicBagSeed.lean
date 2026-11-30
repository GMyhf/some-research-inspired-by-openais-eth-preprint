import Paper7.DNNFOriginalPublicBagSweep

/-! Load an incoming original name into the persistent carry register.
The actual first file bit provides the presence mark, and the digit
addresses form the original consecutive name field. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter

def seedMoves (x carry a : ℕ) : List Flat.Scatter.Move:=
  (0,carry)::Cell.Packed.Writer.series x x (carry+1) (carry+1) 1 a
def seed (x carry a : ℕ):=Flat.Scatter.program (seedMoves x carry a)
def rawAddress (x : ℕ) : Port a→ℕ | .present=>0 | .bit j=>x+j.val

theorem seed_located (x carry a : ℕ) (r : Flat.Scatter.Move) (hr : r∈seedMoves x carry a) :
    ∃p : Port a,r=(rawAddress x p,spot carry p) := by
  rcases List.mem_cons.mp hr with rfl|tail
  · exact ⟨.present,rfl⟩
  · obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp tail
    simp [Cell.Packed.Writer.pair] at hit
    obtain rfl:=hit
    exact ⟨.bit ⟨i,List.mem_range.mp hi⟩,by simp [rawAddress,spot,offset,add_comm,add_left_comm]⟩

theorem seed_port (x carry : ℕ) (p : Port a) : (rawAddress x p,spot carry p)∈seedMoves x carry a:=by
  cases p with
  | present=>exact List.mem_cons_self
  | bit j=>
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨j.val,List.mem_range.mpr j.isLt,by simp [Cell.Packed.Writer.pair,rawAddress,spot,offset,add_comm,add_left_comm]⟩

theorem seed_word (m : ℤ→Bool) (x carry a : ℕ) (field : x+a≤carry) (mark : 0<carry) :
    ∀p : Port a,word (rows 0 m (seed x carry a)) carry p=m (rawAddress x p) := by
  have lo (r : Flat.Scatter.Move) (hr : r∈seedMoves x carry a) : r.1<carry:=by
    obtain ⟨p,rfl⟩:=seed_located _ _ _ r hr
    cases p with
    | present=>exact mark
    | bit j=>change x+j.val<carry;have:=j.isLt;omega
  have hi (r : Flat.Scatter.Move) (hr : r∈seedMoves x carry a) : carry≤r.2:=by
    obtain ⟨p,rfl⟩:=seed_located _ _ _ r hr;exact Nat.le_add_right _ _
  have same (p : Flat.Scatter.Move) (hp : p∈seedMoves x carry a) (q : Flat.Scatter.Move) (hq : q∈seedMoves x carry a) (e : p.2=q.2) : p.1=q.1:=by
    obtain ⟨i,rfl⟩:=seed_located _ _ _ p hp
    obtain ⟨j,rfl⟩:=seed_located _ _ _ q hq
    exact congrArg (rawAddress x) (unique i j (Nat.add_left_cancel e))
  exact fun p=>Flat.Scatter.recovered m _ carry lo hi same _ (seed_port x carry p)

theorem seed_low (m : ℤ→Bool) (x carry a i : ℕ) (lo : i<carry) : rows 0 m (seed x carry a) i=m i := by
  apply Flat.Scatter.outside
  intro r hr
  obtain ⟨p,rfl⟩:=seed_located _ _ _ r hr
  change i≠carry+offset p
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.seed_word
