import Paper7.WordMemoryPublicAuxiliaryOrder

/-! Direct relabelling of original block inputs preserves all original
gate values and their order. This applies to the actual adjacent memory
test, including its equality and zero-test subcircuits. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
open GateClauses

def relabel : {I J O : Type} → Block I O → (I → J) → Block J O
  | _,_,_,.wire u,f=>.wire (f ∘ u)
  | _,_,_,.constant b,_=>.constant b
  | _,_,_,.binary g a b,f=>.binary g (f a) (f b)
  | _,_,_,.seq a b,f=>.seq (relabel a f) b
  | _,_,_,.fork a b,f=>.fork (relabel a f) (relabel b f)
  | _,_,_,.aig G ins out,f=>.aig G (f ∘ ins) out

theorem relabel_run {I J O : Type} (c : Block I O) (f : I → J) (v : J → Bool):
    (relabel c f).run v=c.run (v ∘ f):=by
  induction c with
  | wire | constant | binary | aig=>rfl
  | seq a b left_ _=>change b.run ((relabel a f).run v)=_;rw [left_];rfl
  | fork a b left_ right_=>change Sum.elim ((relabel a f).run v) ((relabel b f).run v)=_;rw [left_,right_];rfl

theorem relabel_values {I J O : Type} (c : Block I O) (f : I → J) (v : J → Bool):
    values (relabel c f) v=values c (v ∘ f):=by
  induction c with
  | wire | constant | binary | aig=>rfl
  | seq a b left_ _=>change values (relabel a f) v++values b ((relabel a f).run v)=_;rw [left_,relabel_run];rfl
  | fork a b left_ right_=>change values (relabel a f) v++values (relabel b f) v=_;rw [left_,right_];rfl

theorem relabel_combine {I J : Type} (op : Bool → Bool → Bool) (a b : Block I Unit) (f : I → J):
    relabel (Block.combine op a b) f=Block.combine op (relabel a f) (relabel b f):=rfl

theorem relabel_eq {I J : Type} (w : ℕ) (a b : Fin w → I) (f : I → J):
    relabel (Block.equal w a b) f=Block.equal w (f ∘ a) (f ∘ b):=by
  induction w with
  | zero=>rfl
  | succ w ih=>rw [Block.equal,relabel_combine,ih,Block.equal];rfl

theorem relabel_zero {I J : Type} (w : ℕ) (a : Fin w → I) (f : I → J):
    relabel (zeroTest w a) f=zeroTest w (f ∘ a):=by
  induction w with
  | zero=>rfl
  | succ w ih=>rw [zeroTest,relabel_combine,ih,zeroTest];rfl

theorem relabel_one {I J : Type} (r : Row I b B t) (p : Option (Row I b B t)) (f : I → J):
    relabel (one r p) f=one (f ∘ r) (p.map (fun a=>f ∘ a)):=by
  cases p with
  | none=>rw [one,relabel_combine,relabel_zero];rfl
  | some p=>
    rw [one,relabel_combine]
    change Block.combine _ _ (choose (relabel (Block.equal _ _ _) f) (relabel (Block.equal _ _ _) f) (relabel (zeroTest _ _) f))=_
    rw [relabel_eq,relabel_eq,relabel_zero];rfl

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.relabel_values
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Adjacent.relabel_one
