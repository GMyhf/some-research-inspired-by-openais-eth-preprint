import SharpFlowerCurrentCodec

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure ChildCodec (k : ℕ) where
  vars : ℕ
  M : ℕ
  fuel : ℕ
  left : List (Finset (Fin (2*vars)))
  right : List (Finset (Fin (2*vars)))

namespace ChildCodec
variable {k : ℕ}
def header (x : ChildCodec k) : Word := pair (tally x.vars) (tally x.M)
def a (x : ChildCodec k) : AnyBitmap k := ⟨2*x.vars,x.left⟩
def b (x : ChildCodec k) : AnyBitmap k := ⟨2*x.vars,x.right⟩
def input (x : ChildCodec k) : Word :=
  pair x.header (pair (childFrame x.fuel (records x.left)) (childFrame x.fuel (records x.right)))
def mid (x : ChildCodec k) : Word :=
  pair x.header (pair (childFrame x.fuel x.a.vector) (childFrame x.fuel (records x.right)))
def output (x : ChildCodec k) : Word :=
  pair x.header (pair (childFrame x.fuel x.a.vector) (childFrame x.fuel x.b.vector))

private theorem double {s : ChildCodec k→Word}
    (q : Prints s (fun x=>tally x.vars)) : Prints s (fun x=>tally (2*x.vars)) := by
  apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
    (fun _=>q) ((Term.var 0).plus (.var 0))).congr
  intro x
  simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]

/-- The exact original header and both child fuel fields are retained
as actual wires. Independent ordinary total bitmap calls replace each
compact clause file, in left-to-right order. -/
theorem actual (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : ChildCodec k→ℕ, ∀ x : ChildCodec k,
      ∃ t≤T x, FileCall.Returns Z o (Fields.word x.input) (Fields.word x.output) t (W x) := by
  obtain ⟨D,A,a,B,b,H,h,T,W,_,go⟩ := AnyBitmap.actual_total_bitmap k
  have lp : Prints (input (k:=k)) (fun x=>x.a.input) :=
    (double (fst_ _ _).first).both (snd_ _ _).first.second
  have rp : Prints (mid (k:=k)) (fun x=>x.b.input) :=
    (double (fst_ _ _).first).both (snd_ _ _).second.second
  have lpost : Prints (fun x : ChildCodec k=>pair x.a.vector x.input) mid := by
    let s := fun x : ChildCodec k=>pair x.a.vector x.input
    have ans : Prints s (fun x=>x.a.vector) := fst_ _ _
    have old : Prints s input := snd_ _ _
    exact old.first.both ((old.second.first.first.both ans).both old.second.second)
  have rpost : Prints (fun x : ChildCodec k=>pair x.b.vector x.mid) output := by
    let s := fun x : ChildCodec k=>pair x.b.vector x.mid
    have ans : Prints s (fun x=>x.b.vector) := fst_ _ _
    have old : Prints s mid := snd_ _ _
    exact old.first.both (old.second.first.both (old.second.second.first.both ans))
  obtain ⟨L,l,C,c,left_⟩ := callback lp lpost D.device D.out
  obtain ⟨R,r,E,e,right_⟩ := callback rp rpost D.device D.out
  let time (x : AnyBitmap k) := A*(x.input.length+1)^a+1+B*(x.input.length+1)^b+T x
  let cap (x : AnyBitmap k) := max (A*(x.input.length+1)^a) (B*(x.input.length+1)^b+W x)
  let lc (x : ChildCodec k) := C*(x.input.length+x.a.vector.length+1)^c
  let rc (x : ChildCodec k) := E*(x.mid.length+x.b.vector.length+1)^e
  refine ⟨call L l R,slot l r,fun x=>lc x+time x.a+1+rc x+time x.b,
    fun x=>max (lc x+cap x.a) (rc x+cap x.b),?_⟩
  intro x
  obtain ⟨u,hu,a_⟩ := go x.a
  obtain ⟨v,hv,b_⟩ := go x.b
  obtain ⟨s,hs,al⟩ := left_ x u (cap x.a) a_
  obtain ⟨t,ht,br⟩ := right_ x v (cap x.b) b_
  obtain ⟨z,hz,done_⟩ := FileCall.executed L l R r _ _ _ s t _ _ al br
  refine ⟨z,?_,done_⟩
  change u≤time x.a at hu
  change v≤time x.b at hv
  change s≤lc x+u at hs
  change t≤rc x+v at ht
  change z≤lc x+time x.a+1+rc x+time x.b
  omega
end ChildCodec

#print axioms ChildCodec.actual
end ETHSharpOuter.SparseDfs.Flower
