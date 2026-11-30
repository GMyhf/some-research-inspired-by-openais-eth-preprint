import Paper7.NormalBarrierOwnerStates

/-! Enumerating precisely the crossing states factors every two-ended
network with a unique reader for each original Boolean coordinate.
The proof allows arbitrary loops, parallel edges, empty alphabets,
nonuniform tables and a different alphabet on every edge. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators
variable {E V I R:Type*} [Fintype E] [Fintype V] [Fintype I] [DecidableEq E] [DecidableEq V] [DecidableEq I]
  [CommSemiring R]
variable (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) [∀e,Fintype (Q e)]

def vertices (c:V→Bool) := Finset.univ.filter (fun v => c v=true)
def originals := Finset.univ.filter (fun i => c (G.owner i)=true)
abbrev Table (G:Geometry E V I) (Q:E→Type*) (R:Type*) := (v:V)→(G.bits v→Bool)→((e:G.inc v)→Q e.val)→R

def contract (F:Table G Q R) (x:I→Bool) : R :=
  ∑s:(e:E)→Q e,∏v,F v (fun i => x i.val) (fun e => s e.val)

omit [Fintype E] [DecidableEq E] [DecidableEq V] [DecidableEq I] in
theorem owned_west (v:vertices c) (i:G.bits v.val) : i.val∈originals G c := by
  simp only [originals,Finset.mem_filter,Finset.mem_univ,true_and,i.property]
  exact (Finset.mem_filter.mp v.property).2

omit [Fintype E] [DecidableEq E] in
theorem owned_east (v:↥((vertices c)ᶜ:Finset V)) (i:G.bits v.val) : i.val∈(originals G c)ᶜ := by
  have no := Finset.mem_compl.mp v.property
  simpa [originals,vertices,i.property] using no

def westProduct (F:Table G Q R) (x:originals G c→Bool) (C:Piece (G.tag c) Q .cut) (L:Piece (G.tag c) Q .west) : R :=
  ∏v:vertices c,F v.val (fun i => x ⟨i.val,owned_west G c v i⟩)
    (westState G c Q C L (Finset.mem_filter.mp v.property).2)

def eastProduct (F:Table G Q R) (x:↥((originals G c)ᶜ:Finset I)→Bool) (C:Piece (G.tag c) Q .cut) (B:Piece (G.tag c) Q .east) : R :=
  ∏v:↥((vertices c)ᶜ:Finset V),F v.val (fun i => x ⟨i.val,owned_east G c v i⟩)
    (eastState G c Q C B (by have no := Finset.mem_compl.mp v.property; simpa [vertices] using no))

def westSum (F:Table G Q R) (x:originals G c→Bool) (C:Piece (G.tag c) Q .cut) := ∑L,westProduct G c Q F x C L
def eastSum (F:Table G Q R) (x:↥((originals G c)ᶜ:Finset I)→Bool) (C:Piece (G.tag c) Q .cut) := ∑B,eastProduct G c Q F x C B

omit [Fintype E] [DecidableEq E] [∀e,Fintype (Q e)] in
theorem glued (F:Table G Q R) (x:I→Bool) (C:Piece (G.tag c) Q .cut) (L:Piece (G.tag c) Q .west)
    (B:Piece (G.tag c) Q .east) :
    (∏v,F v (fun i => x i.val) (fun e => paste (G.tag c) Q C L B e.val))=
      westProduct G c Q F (fun i => x i.val) C L*eastProduct G c Q F (fun i => x i.val) C B := by
  let f (v:V) := F v (fun i => x i.val) (fun e => paste (G.tag c) Q C L B e.val)
  change ∏v,f v=_
  rw [←Finset.prod_mul_prod_compl (vertices c) f,←Finset.prod_coe_sort (vertices c) f,←Finset.prod_coe_sort (vertices c)ᶜ f]
  congr 1
  · apply Finset.prod_congr rfl; intro v _
    dsimp only [f]; congr 1; funext e; exact west_eq G c Q C L B _ e
  · apply Finset.prod_congr rfl; intro v _
    dsimp only [f]; congr 1; funext e; exact east_eq G c Q C L B _ e

theorem factorization (F:Table G Q R) (x:I→Bool) :
    contract G Q F x=∑C,westSum G c Q F (fun i => x i.val) C*eastSum G c Q F (fun i => x i.val) C := by
  let e := (pieces (G.tag c) Q).symm
  let f (s:(e:E)→Q e) := ∏v,F v (fun i => x i.val) (fun p => s p.val)
  change ∑s,f s=_
  rw [←Equiv.sum_comp e f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro C _
  rw [Fintype.sum_prod_type,westSum,eastSum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro L _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B _
  exact glued G c Q F x C L B

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem states : Fintype.card (Piece (G.tag c) Q .cut)=∏e:{e:E // G.tag c e=.cut},Fintype.card (Q e.val) :=
  Fintype.card_pi

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.factorization
