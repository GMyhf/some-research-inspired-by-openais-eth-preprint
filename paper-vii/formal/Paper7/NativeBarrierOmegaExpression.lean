import Paper7.NativeBarrierProbeCarry
import Paper7.NativeJetExpressionStore

namespace Paper7.NativeBarrierOmega
open PermissionWordExpression
abbrev Key:=(Bool×Bool)⊕(Bool⊕Unit)
def kernel (u v:Bool):E Key:=.input (.inl (u,v))
def bit (s:Bool):E Key:=.input (.inr (.inl s))
def one:E Key:=.input (.inr (.inr ()))
def add (a b:E Key):E Key:=.gate .add a b
def sub (a b:E Key):E Key:=.gate .sub a b
def mul (a b:E Key):E Key:=.gate .mul a b
def argument (row side x:Bool):E Key:=
  if x then add (kernel row false) (mul (kernel row true) (bit side))
  else mul (kernel row true) (bit side)
def omega (side x:Bool):E Key:=
  mul (add one (mul (sub (add (bit side) (bit side)) one) (argument false side x)))
    (add (sub one (bit side)) (argument true side x))
def pair (xy:Bool×Bool):E Key:=mul (omega false xy.1) (omega true xy.2)
def values {R:Type} [CommRing R] (K:Bool×Bool→R) (b:Bool→Bool):Key→R:=
  Sum.elim K (Sum.elim (fun side=>if b side then 1 else 0) (fun _=>1))

def formula {R:Type} [CommRing R] (K:Bool×Bool→R) (b x:Bool):R:=
  (1+((if b then 2 else 0)-1)*((if x then K (false,false) else 0)+(if b then K (false,true) else 0)))*
    ((if b then 0 else 1)+(if x then K (true,false) else 0)+(if b then K (true,true) else 0))

theorem omega_value {R:Type} [CommRing R] (K:Bool×Bool→R) (b:Bool→Bool) (side x:Bool):
    (omega side x).eval (values K b)=formula K (b side) x:=by
  cases h:b side <;> cases x <;>
    simp [omega,argument,kernel,bit,one,add,sub,mul,E.eval,PermissionWordExpression.Op.eval,values,formula,h] <;> ring

theorem pair_value {R:Type} [CommRing R] (K:Bool×Bool→R) (b:Bool→Bool) (xy:Bool×Bool):
    (pair xy).eval (values K b)=formula K (b false) xy.1*formula K (b true) xy.2:=by
  change (omega false xy.1).eval (values K b)*(omega true xy.2).eval (values K b)=_
  rw [omega_value,omega_value]

open NativeBarrier NativeBarrierSeats NativeBarrierHost NativeNetwork NativePackets
theorem original {I R:Type} [Fintype I] [CommRing R] {k r c:ℕ}
    (γ:SourceSeats.Word (k+1) r) (copies:I↪Fin c) (switch:I→Bool) (T:(I→Bool)→R)
    (K:MatrixEntry (packing γ copies switch T).P R) (i:I) (x:Bool):
    omegaWeight γ copies switch T K i x=
      formula (fun uv=>K (packetIndex γ copies i) (slot k uv.1) (slot k uv.2)) (switch i) x:=by
  cases h:switch i <;> cases x <;> simp [omegaWeight,blend,row,formula,h]
  all_goals ring

end Paper7.NativeBarrierOmega
#print axioms Paper7.NativeBarrierOmega.pair_value
#print axioms Paper7.NativeBarrierOmega.original
