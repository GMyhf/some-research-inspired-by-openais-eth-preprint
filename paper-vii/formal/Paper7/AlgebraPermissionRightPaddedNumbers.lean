import Paper7.AlgebraPermissionRightBareGeometry
import Paper7.AlgebraPermissionRightDepthPrepare

/-! The actual negative-unit padding count and the pointer width of the
canonical signed enlarged file, computed from the original public shape. -/
namespace Paper7.PermissionRightPaddedNumbers
open DefinitionalCNF PermissionIndexedFile PermissionUniversalSchedule PermissionRightBareParameters PermissionRightDepthPrepare
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionRightBareGeometry PermissionRightPageNumber
def halfMass:Term 6:=(((aa.times aa).times cc).times (((Term.constant 2).times u).times u))
def fill:Term 7:=(halfMass.minus wire).up
def digits:Term 7:=(Term.constant 131072).times index
variable {n:ℕ} (F:CNF (Fin n))
def h:=occ F
def filler:=M F/2-h F
def lam:=lambda (n+F.length) (h F)

theorem half_mass:2*halfMass.eval (env F)=M F:=by
  obtain ⟨_,aa_,cc_,ww_,_,size_⟩:=numbers F
  have length_:ww.eval (env F)=(2*(u.eval (env F)))^2:=by
    change (PermissionRightScheduleTerms.power _ 2).eval _=_
    rw [PermissionRightScheduleTerms.power_value]
    change (u.eval (env F)+u.eval (env F))^2=_;ring
  change 2*((((aa.times aa).times cc).times (((Term.constant 2).times u).times u)).eval (env F))=_
  rw [Term.times_value,Term.times_value,Term.times_value,Term.times_value,Term.times_value]
  change 2*(aa.eval (env F)*aa.eval (env F)*cc.eval (env F)*(2*u.eval (env F)*u.eval (env F)))=_
  have all_:M F=aa.eval (env F)*aa.eval (env F)*cc.eval (env F)*ww.eval (env F):=by
    rw [aa_,cc_,ww_];exact size_.symm
  rw [all_,length_];ring
theorem filled:fill.eval (full F)=filler F:=by
  rw [fill,full,Term.lifted];change halfMass.eval (env F)-wire.eval (env F)=_
  rw [(numbers F).1];have val:=half_mass F;unfold filler h;omega
theorem width_:width (n+filler F) (F.length+filler F)=lam F:=by
  let s:=n+F.length;let h:=occ F;let lam₀:=lam F;let M₀:=M F
  have budget_:s+2*h+2<2^(lam₀-2):=budget s h
  have m_:M₀=3*2^(lam₀-2):=rfl
  have m2:2∣M₀:=⟨halfMass.eval (env F),(half_mass F).symm⟩
  have l2:4*2^(lam₀-2)=2^lam₀:=(PermissionUniversalSchedule.original s h).2.1
  have high_:2≤lam₀:=by have d:0<depth s h:=(sizes s h).1;change 2≤131072*depth s h;omega
  have half_:2^(lam₀-1)=2*2^(lam₀-2):=by rw [Nat.mul_comm 2,←pow_succ,show lam₀-2+1=lam₀-1 by omega]
  have orig:s=n+F.length:=rfl
  have pad:filler F=M₀/2-h:=rfl
  have top:n+filler F+(F.length+filler F)+1≤2^lam₀:=by omega
  have low:2^(lam₀-1)<n+filler F+(F.length+filler F)+1:=by omega
  have lo:lam₀-1<Nat.clog 2 (n+filler F+(F.length+filler F)+1):=
    (Nat.lt_clog_iff_pow_lt (by decide)).mpr low
  exact le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr top) (by change lam₀≤Nat.clog 2 _;omega)
theorem measured:digits.eval (full F)=width (n+filler F) (F.length+filler F):=by
  rw [width_];change ((Term.constant 131072).times index).eval (extend (env F) (depth_ F))=_
  rw [Term.times_value,index_value];rfl

#print axioms measured
#print axioms filled
end Paper7.PermissionRightPaddedNumbers
