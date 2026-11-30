import Paper7.NativePhysicalPacketFormat

/-! Every address in the public program is evaluated at the five
integers physically discovered on the same input. All numeric bounds
include the original grid width at active graph nodes. -/
namespace Paper7.NativePhysicalSlots.File
open ModeLabels SelectedRows NativePacketPublicSource FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Stream
def env (w ell n a B E d K p g t q i:ℕ):Fin 18→ℕ:=found (sourceDims w ell n a B E d K p g t q i) B w K a d

theorem original_value (i:Fin 13) (v:Fin 13→ℕ) (B w K a d:ℕ):(orig i).eval (found v B w K a d)=v i:=by
  simp only [orig,dx,found,Term.lifted,Term.eval]
theorem calculated (v:Fin 13→ℕ) (B w K a d:ℕ):
    let z:=found v B w K a d
    wb.eval z=B.size ∧ expWidth.eval z=w.size ∧ modeWidth.eval z=K.size ∧ side.eval z=2^a ∧ half.eval z=2^d:=by
  simp only [wb,expWidth,modeWidth,side,half,found,Term.lifted,index_value,and_self]

theorem ceilings (w ell n a B E d K p g t q i:ℕ) (fits:2^a≤E+1) (active:d<a):
    let N:=budget w ell n a B E d K p g t q i;let S:=2^(d+1)
    (64+2*2^a+w+ell+n+K+q+i<N) ∧ B<N ∧ w<N ∧ K<N ∧ 2^a<N ∧ 2^d<N ∧
    (ell+1)*(n+1)*w+E*edgeWidth a B+B*(2*a)*6+w.size*K*S*B≤N:=by
  have hb:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
  have hw:w.size≤w:=Nat.size_le.mpr Nat.lt_two_pow_self
  have hr:2^(d+1)≤2^a:=Nat.pow_le_pow_right (by decide) active
  have hs:2^d≤2^a:=Nat.pow_le_pow_right (by decide) active.le
  have geo:E*(B.size+a+2)≤E*(B+a+2):=Nat.mul_le_mul_left _ (by omega)
  have address:w.size*K*2^(d+1)*B≤w*K*(E+1)*B:=Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hw) (hr.trans fits))
  dsimp only [budget,edgeWidth];omega

theorem raw_budget (w ell n a B E d K p g t q i:ℕ):
    (reserve dx).eval (sourceDims w ell n a B E d K p g t q i)=budget w ell n a B E d K p g t q i:=by rw [reserved];rfl

theorem frame (w ell n a B E d K p g t q i:ℕ):
    let v:=env w ell n a B E d K p g t q i
    let U:=budget w ell n a B E d K p g t q i
    let pay:=(ell+1)*(n+1)*w;let labels:=pay+E*edgeWidth a B
    lanes.val v=⟨U,U,pay,labels,B.size,a,E,p,d,g,2^a⟩ ∧
    modeBank.val v=⟨labels+B*(2*a)*6,w.size,K,2^(d+1)⟩ ∧
    payloadEnd.eval v=pay ∧ coefficientAt.eval v=ell*(n+1)*w ∧ ending.eval v=(n+1)*w:=by
  let v:=sourceDims w ell n a B E d K p g t q i
  obtain ⟨wb_,w_,_,side_,half_⟩:=calculated v B w K a d
  have old (j:Fin 13):(orig j).eval (env w ell n a B E d K p g t q i)=v j:=original_value j v B w K a d
  have bv:(reserve orig).eval (env w ell n a B E d K p g t q i)=budget w ell n a B E d K p g t q i:=by
    rw [reserved]
    simp only [Family.Window.args,old];rfl
  dsimp only;change wb.eval (env w ell n a B E d K p g t q i)=_ at wb_
  change expWidth.eval (env w ell n a B E d K p g t q i)=_ at w_
  change side.eval (env w ell n a B E d K p g t q i)=_ at side_
  change half.eval (env w ell n a B E d K p g t q i)=_ at half_
  simp only [lanes,Lane.val,Lane.map,modeBank,ModeBank.val,ModeBank.map,modesAt,labelAt,payloadEnd,coefficientAt,ending,span,
    Term.times_value,Term.plus,Term.eval,Bin.eval,old,bv,wb_,w_,side_,half_]
  change _=(_ : Lane ℕ) ∧ _=(_ : ModeBank ℕ) ∧ _=_ ∧ _=_ ∧ _=_
  have eq:ell*(n+1)*w+(n+1)*w=(ell+1)*(n+1)*w:=by ring
  simp only [show v 0=w from rfl,show v 1=ell from rfl,show v 2=n from rfl,show v 3=a from rfl,
    show v 4=B from rfl,show v 5=E from rfl,show v 6=d from rfl,show v 7=K from rfl,
    show v 8=p from rfl,show v 9=g from rfl,edgeWidth,pow_succ,Nat.mul_comm 2 (2^d),eq,and_self]


end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.ceilings
#print axioms Paper7.NativePhysicalSlots.File.frame
