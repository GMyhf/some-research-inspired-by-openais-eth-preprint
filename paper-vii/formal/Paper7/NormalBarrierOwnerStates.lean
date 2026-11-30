import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite alphabets can differ from edge to edge and may be empty.
A tuple of all edge states is in bijection with crossing, private-left
and private-right tuples in a physical two-ended graph. -/

namespace Paper7.NormalBarrier.OwnerCut
open scoped BigOperators

inductive Place where | west | east | cut deriving DecidableEq

structure Geometry (E V I:Type*) where
  first : E→V
  last : E→V
  owner : I→V

variable {E V I:Type*}
def Geometry.inc (G:Geometry E V I) (v:V) := {e:E // G.first e=v ∨ G.last e=v}
def Geometry.bits (G:Geometry E V I) (v:V) := {i:I // G.owner i=v}
def Geometry.tag (G:Geometry E V I) (c:V→Bool) (e:E) : Place :=
  if c (G.first e) then (if c (G.last e) then .west else .cut)
  else (if c (G.last e) then .cut else .east)

theorem Geometry.left_tag (G:Geometry E V I) (c:V→Bool) {v:V} (hv:c v=true) (e:G.inc v) : G.tag c e.val≠.east := by
  rcases e.property with eq|eq <;> simp [Geometry.tag,eq,hv] <;> split <;> decide

theorem Geometry.right_tag (G:Geometry E V I) (c:V→Bool) {v:V} (hv:c v=false) (e:G.inc v) : G.tag c e.val≠.west := by
  rcases e.property with eq|eq <;> simp [Geometry.tag,eq,hv] <;> split <;> decide

abbrev Piece (f:E→Place) (Q:E→Type*) (b:Place) := (e:{i:E // f i=b})→Q e.val

def paste (f:E→Place) (Q:E→Type*) (C:Piece f Q .cut) (L:Piece f Q .west) (R:Piece f Q .east) (i:E) : Q i :=
  if h:f i=.west then L ⟨i,h⟩ else if h':f i=.east then R ⟨i,h'⟩ else C ⟨i,by cases eq:f i <;> simp_all⟩

def pieces (f:E→Place) (Q:E→Type*) : ((e:E)→Q e) ≃ Piece f Q .cut × (Piece f Q .west × Piece f Q .east) where
  toFun U := (fun e => U e.val,fun e => U e.val,fun e => U e.val)
  invFun t := paste f Q t.1 t.2.1 t.2.2
  left_inv x := by funext i; cases eq:f i <;> simp [paste,eq]
  right_inv t := by
    rcases t with ⟨b,l,r⟩
    apply Prod.ext
    · funext e; simp [paste,e.property]
    · apply Prod.ext <;> funext e <;> simp [paste,e.property]

def westState (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) (C:Piece (G.tag c) Q .cut)
    (L:Piece (G.tag c) Q .west) {v:V} (hv:c v=true) (e:G.inc v) : Q e.val :=
  if h:G.tag c e.val=.west then L ⟨e.val,h⟩ else C ⟨e.val,by have h' := G.left_tag c hv e; cases k:G.tag c e.val <;> simp_all⟩

def eastState (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) (C:Piece (G.tag c) Q .cut)
    (R:Piece (G.tag c) Q .east) {v:V} (hv:c v=false) (e:G.inc v) : Q e.val :=
  if h:G.tag c e.val=.east then R ⟨e.val,h⟩ else C ⟨e.val,by have h' := G.right_tag c hv e; cases k:G.tag c e.val <;> simp_all⟩

theorem west_eq (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) (C:Piece (G.tag c) Q .cut)
    (L:Piece (G.tag c) Q .west) (R:Piece (G.tag c) Q .east) {v:V} (hv:c v=true) (e:G.inc v) :
    paste (G.tag c) Q C L R e.val=westState G c Q C L hv e := by
  have h := G.left_tag c hv e
  cases k:G.tag c e.val <;> simp_all [paste,westState]

theorem east_eq (G:Geometry E V I) (c:V→Bool) (Q:E→Type*) (C:Piece (G.tag c) Q .cut)
    (L:Piece (G.tag c) Q .west) (R:Piece (G.tag c) Q .east) {v:V} (hv:c v=false) (e:G.inc v) :
    paste (G.tag c) Q C L R e.val=eastState G c Q C R hv e := by
  have h := G.right_tag c hv e
  cases k:G.tag c e.val <;> simp_all [paste,eastState]

end Paper7.NormalBarrier.OwnerCut

#print axioms Paper7.NormalBarrier.OwnerCut.pieces
