import Paper7.DNNFOriginalPublicArity
import Paper7.WordMultiTapeStreamingSweep

/-! The original public width is one unary word reused at every branch.
The fixed transducer reads that physical word forward and then rewinds it
at each join and after the final source token. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width
open WordSimulation WordSimulation.MultiTape

inductive Phase where | scan | forward (join : Bool) | backward (join : Bool) | done
def num : Phase→Fin 8 | .scan=>0 | .forward false=>1 | .forward true=>2 | .backward false=>3 | .backward true=>4 | .done=>5
def phase (k : Fin 8) : Phase :=
  match k.val with | 0=>.scan | 1=>.forward false | 2=>.forward true | 3=>.backward false | 4=>.backward true | _=>.done
def register : Streaming.Alphabet Phase 3 where
  put x:=bits (BitVec.ofFin (num x) : BitVec 3)
  get v:=phase (bitWord v).toFin
  exact:=by intro x;rw [bitWord_bits,BitVec.toFin_ofFin];cases x with | scan|done=>rfl | forward b|backward b=>cases b <;> rfl

def alphabet : Streaming.Alphabet (Option Bool) 2 where
  put:=slot
  get v:=cellOf (v 0) (v 1)
  exact:=cell_slot

def arity : Arity→Fin 2→Bool | .atom=>![false,false] | .unary=>![true,false] | .binary=>![false,true]

def rule : Phase→Option Bool→Option Bool→Streaming.Rule Phase Arity
  | .scan,some false,_=>⟨.scan,2,1,some .atom⟩
  | .scan,some true,_=>⟨.forward true,2,2,none⟩
  | .scan,none,_=>⟨.forward false,1,2,none⟩
  | .forward b,_,some true=>⟨.forward b,1,2,some .unary⟩
  | .forward b,_,_=>⟨.backward b,1,0,some .unary⟩
  | .backward b,_,some true=>⟨.backward b,1,0,none⟩
  | .backward true,_,_=>⟨.scan,1,1,some .binary⟩
  | .backward false,_,_=>⟨.done,1,1,none⟩
  | .done,_,_=>⟨.done,1,1,none⟩

def schema : Streaming.Schema Phase (Option Bool) (Option Bool) Arity 3 2 := ⟨register,alphabet,alphabet,arity,.atom,rule⟩

def unary (w : ℕ) (z : ℤ) : Option Bool :=
  if z≤0 then none else if z≤(w:ℤ) then some true else if z=(w:ℤ)+1 then some false else none

def forwardEnd (b : Bool) : Phase := if b then .scan else .done
def unitOut (w : ℕ) (b : Bool) := padding w++(if b then [.binary] else [])

theorem loop (f : ℤ→Option Bool) (w : ℕ) (b : Bool) (p : ℤ) (ys : List Arity) :
    Streaming.Runs schema f (unary w) ⟨.forward b,p,1,ys⟩ (2*w+2) ⟨forwardEnd b,p,0,ys++unitOut w b⟩ := by
  let block:=ys++List.replicate w Arity.unary
  let full:=block++[.unary]
  have up (j : Fin w) : unary w (1+(j.val:ℤ)*displacement 2)=some true := by
    have pos : ¬(1+(j.val:ℤ)≤0):=by omega
    have inside : 1+(j.val:ℤ)≤w:=by omega
    simp [unary,displacement,pos,inside]
  have down (j : Fin w) : unary w ((w:ℤ)+(j.val:ℤ)*displacement 0)=some true := by
    have pos : ¬((w:ℤ)-j.val≤0):=by omega
    have inside : (w:ℤ)-j.val≤w:=by omega
    simp [unary,displacement,sub_eq_add_neg] at pos inside ⊢
  have A : Streaming.Runs schema f (unary w) ⟨.forward b,p,1,ys⟩ w ⟨.forward b,p,1+w,block⟩ := by
    simpa [displacement,Streaming.repeat_some,block] using
      Streaming.sweep schema f (unary w) (.forward b) 2 (some .unary) (some true) p rfl w 1 ys up
  have end_ : unary w (1+w)=some false := by simp [unary];omega
  have B : Streaming.Runs schema f (unary w) ⟨.forward b,p,1+w,block⟩ 1 ⟨.backward b,p,w,full⟩ := by
    have eq : (1:ℤ)+w+-1=w:=by omega
    simpa [Streaming.next,schema,rule,end_,displacement,full,eq] using Streaming.single schema f (unary w) ⟨.forward b,p,1+w,block⟩
  have C : Streaming.Runs schema f (unary w) ⟨.backward b,p,w,full⟩ w ⟨.backward b,p,0,full⟩ := by
    simpa [displacement,Streaming.repeat_none] using
      Streaming.sweep schema f (unary w) (.backward b) 0 none (some true) p (by cases b <;> rfl) w w full down
  have D : Streaming.Runs schema f (unary w) ⟨.backward b,p,0,full⟩ 1
      ⟨forwardEnd b,p,0,full++(if b then [.binary] else [])⟩ := by
    cases b with
    | false=>simpa [Streaming.next,schema,rule,unary,forwardEnd,displacement] using Streaming.single schema f (unary w) ⟨.backward false,p,0,full⟩
    | true=>simpa [Streaming.next,schema,rule,unary,forwardEnd,displacement] using Streaming.single schema f (unary w) ⟨.backward true,p,0,full⟩
  have time : w+1+w+1=2*w+2:=by omega
  have out : full++(if b then [Arity.binary] else [])=ys++unitOut w b:=by simp [full,block,unitOut,padding,List.replicate_succ',List.append_assoc]
  simpa only [time,out] using (((A.chain schema B).chain schema C).chain schema D)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width.loop
