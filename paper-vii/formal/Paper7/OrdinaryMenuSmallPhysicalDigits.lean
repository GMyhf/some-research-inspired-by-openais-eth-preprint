import Paper7.OrdinaryMenuPhysicalOrdinate
import Paper7.OrdinaryMenuSmallProbeClocks

/-! Evaluate every permitted address directly on the given physical
layout, with its actual record count in the root modulation rule. The
finite semantic index carries the identical formula and physical seats. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PhysicalDigits
open CNFCloning NativeDfsActive PermissionModulusSchedule OrdinaryMenuDecode
open Boundary.Literal
open scoped Classical

def linear {δ b:ℕ} (l:Layout) (small:lam l.p<b) (occ:∀v,Fintype.card (Fiber l.p.F v)≤δ):Linear.Sources δ b:=
  ⟨⟨l.p,small⟩,⟨l.pos,l.room,occ⟩⟩
def positive {δ b:ℕ} (n:Physical) (small:lam n.p<b) (occ:∀v,Fintype.card (Fiber n.p.F v)≤δ):Positive.Sources δ b:=
  ⟨⟨n.p,small⟩,⟨n.active,n.scarce,occ⟩⟩

def signedShape (l:Layout):Shape:=
  ⟨l.variables_,l.M,l.a,NativePrinted.levels (Nat.clog 2 l.variables_) 0,l.p.n+1,l.M/16⟩
def positiveShape (n:Physical):Shape:=
  ⟨n.obj.v,n.obj.m,ar n.p,NativePrinted.levels (Nat.clog 2 n.obj.v) 0,n.p.n+1,n.obj.m/(4*2^ar n.p)⟩

theorem signed_degree (l:Layout):degree (2^Nat.clog 2 l.variables_)=degree l.variables_:=
  dyadic_degree (two_records _ _ l.pos (Linear.file_level l))
theorem positive_degree (n:Physical):degree (2^Nat.clog 2 n.obj.v)=degree n.obj.v:=
  dyadic_degree (two_records _ _ n.active (Positive.file_level n))
theorem signed_room (l:Layout) (t:(signedShape l).Node):(signedShape l).many t≤2^degree l.variables_:=
  (Linear.file_probes l).trans_eq (congrArg (fun e:ℕ=>2^e) (signed_degree l))
theorem positive_room (n:Physical) (t:(positiveShape n).Node):(positiveShape n).many t≤2^degree n.obj.v:=
  (Positive.file_probes n).trans_eq (congrArg (fun e:ℕ=>2^e) (positive_degree n))

def probe (h:Shape) (t:h.Node) (j:Fin (h.many t)) (fits:h.many t≤2^degree h.s):Probe.Data:=
  ⟨h.s,h.width t,1,j.val,j.isLt.trans_le fits⟩
def positiveAt (n:Physical) (t:(positiveShape n).Node):Physical:={n with t:=t.val}

theorem signed_bit {δ b:ℕ} (l:Layout) (small:lam l.p<b) (occ:∀v,Fintype.card (Fiber l.p.F v)≤δ)
    (t:(signedShape l).Node) (j:Fin ((signedShape l).many t)) (c:Fin (degree l.variables_))
    (i:Fin ((signedShape l).width t)) (high : (l.M / 16) ≤ i.val):
    (Linear.ask (Linear.every (linear l small occ) t j (Fin.cast (signed_degree l).symm c) i high)).answer=
      Payload.digit (Payload.signed l t.val) (probe (signedShape l) t j (signed_room l t)) 0 c.val i.val:=by
  let q:=Linear.ask (Linear.every (linear l small occ) t j (Fin.cast (signed_degree l).symm c) i high)
  exact (Payload.signed_answer q rfl).choose_spec

theorem positive_bit {δ b:ℕ} (n:Physical) (small:lam n.p<b) (occ:∀v,Fintype.card (Fiber n.p.F v)≤δ)
    (t:(positiveShape n).Node) (j:Fin ((positiveShape n).many t)) (c:Fin (degree n.obj.v))
    (i:Fin ((positiveShape n).width t)) (high : (n.obj.m / (4*2^ar n.p)) ≤ i.val):
    (Positive.ask (Positive.every (positive n small occ) t j (Fin.cast (positive_degree n).symm c) i high)).answer=
      Payload.digit (Payload.positive (positiveAt n t)) (probe (positiveShape n) t j (positive_room n t)) 0 c.val i.val:=by
  let q:=Positive.ask (Positive.every (positive n small occ) t j (Fin.cast (positive_degree n).symm c) i high)
  exact (Payload.positive_answer q rfl).choose_spec

#print axioms signed_bit
#print axioms positive_bit
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot.PhysicalDigits
