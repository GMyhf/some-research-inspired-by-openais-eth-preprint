import Paper7.NativeDfsLagrangeOutput
import Paper7.AlgebraPermissionModulusWordOutput
import Paper7.NativePhysicalObservations
import Paper7.WordMultiTapeFamilyWindow

/-! The edge scale determines the original irreducible lift and its
degree. Its complete printed coefficient bank is built beyond the
actual sampled data, with both available to a standard file writer. -/
noncomputable section
namespace Paper7.NativeDfsLagrange.Original
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open PermissionModulusSchedule PermissionCompanionPolynomial PermissionCoordinateInput NativeDfsRing NativePhysicalSlots.File
open PermissionJetRingRegisters Polynomial
open scoped Polynomial

def params (s w ell N d:ℕ):Fin 5→ℕ:=![s,w,ell,N,d]
def modArgs:Fin 2→Term 5:=![.var 0,.var 1]
def ext:Term 5:=PermissionModulusFlag.widthT (.var 0)
def sourceMax:Term 5:=(NativeJetStore.sizeT (.var 1) (.var 2) ext).times (.var 3)
def monicBase:Term 5:=sourceMax.plus (PermissionModulusWordOutput.wordBaseT (.var 0))
def powersBase:Term 5:=monicBase.plus ((Term.var 1).times (offset ext 1))
def bound:Term 5:=((powersBase.plus (NativeFamilyGuard.parameters 5)).plus ext).plus (.constant 4)
def top:Term 5:=PermissionExposedPublicPowers.top powersBase bound
def before:Family 5:=.seq (Family.Window.place PermissionModulusWordOutput.machineFamily modArgs sourceMax)
  (PermissionExposedPublicPowers.family powersBase bound)

theorem log_width (s:ℕ):(edges s-1).size=log_ s:=by
  have lo:= (bounds s).1
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr;have p:edges s≤2^(log_ s):=Nat.le_pow_clog (by decide) _;omega
  · apply (Nat.clog_le_iff_le_pow (by decide:1<2)).2;have p:=Nat.lt_size_self (edges s-1);omega

theorem ceilings (s w ell N d:ℕ):
    let v:=params s w ell N d;let W:=width s
    sourceMax.eval v=NativeJetStore.size w ell W*N ∧ monicBase.eval v=sourceMax.eval v+PermissionModulusWordOutput.wordBase s ∧
    powersBase.eval v=monicBase.eval v+w*(W+1) ∧ bound.eval v=powersBase.eval v+(NativeFamilyGuard.parameters 5).eval v+W+4:=by
  dsimp only;have win:ext.eval (params s w ell N d)=width s:=PermissionModulusFlag.width_value .. 
  have base_:(PermissionModulusWordOutput.wordBaseT (.var 0)).eval (params s w ell N d)=PermissionModulusWordOutput.wordBase s:=by
    simp only [PermissionModulusWordOutput.wordBaseT,PermissionModulusWordOutput.wordBase,Term.plus,Term.eval,Bin.eval,PermissionModulusMachine.address,PermissionModulusFlag.width_value];rfl
  refine ⟨?_,?_,?_,?_⟩
  · simp only [sourceMax,NativeJetStore.sizeT,Term.times_value,win];rfl
  · change _+_=sourceMax.eval _+_;rw [base_]
  · change _+((Term.var 1).times (offset ext 1)).eval _=_
    rw [Term.times_value];change _+_*(ext.eval _+1)=_;rw [win];rfl
  · change _+_+ext.eval _+4=_;rw [win]

theorem shift_view {b:ℕ} {m r:ℤ→Bool} (same:Corresponds (b+·) m r) (i w:ℕ):
    view m (b+i) w=view r i w:=by
  simp only [view_ofFn];apply congrArg List.ofFn;funext j
  simpa only [Nat.add_assoc] using same (i+j.val)

theorem measured (s w ell N d:ℕ) (xs:List Bool):
    let v:=params s w ell N d;let U:=bound.eval v;let b:=powersBase.eval v;let C:=top.eval v
    let m:=rows 0 (memory xs) (before.rows v);let f:=PermissionModulusLift.lifted s
    Powers m b U C ∧ (∀j:ℕ,j<sourceMax.eval v → m j=memory xs j) ∧
      ∀j<width s+1,view m (monicBase.eval v+w*j) w=encode w (TruncatedProbeMenu.reduce w (f.coeff j)):=by
  let v:=params s w ell N d;let B:=sourceMax.eval v;let a:=monicBase.eval v;let b:=powersBase.eval v
  let m:=memory xs;let lc:=Flat.logical (B+·) m;let F:=PermissionModulusWordOutput.machineFamily
  let mid:=rows 0 m ((Family.Window.place F modArgs sourceMax).rows v)
  let out:=rows 0 mid ((PermissionExposedPublicPowers.family powersBase bound).rows v)
  have local_:=Family.Window.run_exact F modArgs sourceMax v m lc (by intro i;simp only [lc,Flat.logical,Int.toNat_natCast];rfl)
  have power_:=power_grid powersBase bound v mid
  obtain ⟨_,ab,ba,_⟩:=ceilings s w ell N d
  change a=B+PermissionModulusWordOutput.wordBase s at ab
  change b=a+w*(width s+1) at ba
  let uv:=Family.Window.args modArgs v
  have value:=PermissionModulusWordOutput.values (.var (k:=2) 0) (.var 1) uv lc
  have dw:F.rows uv=(PermissionModulusWordOutput.allT (.var 0) (.var 1)).rows uv:=by unfold F PermissionModulusWordOutput.machineFamily;rfl
  have combine:rows 0 m (before.rows v)=out:=by rw [before,Family.rows,rows_append]
  dsimp only;rw [show rows 0 (memory xs) (before.rows (params s w ell N d))=out from combine]
  refine ⟨power_.1,?_,?_⟩
  · intro j hj;change j<B at hj;exact (power_.2 j (by change j<b;omega)).trans (local_.2 j hj)
  · intro j hj;have W:w*j+w≤w*(width s+1):=NativeHermiteMachine.before w j (width s+1) hj
    have got:=value j hj
    change view (rows 0 lc ((PermissionModulusWordOutput.allT (.var 0) (.var 1)).rows uv)) (PermissionModulusWordOutput.wordBase s+w*j) w=_ at got
    have trans:=shift_view local_.1 (PermissionModulusWordOutput.wordBase s+w*j) w
    rw [dw] at trans
    have loc:monicBase.eval v+w*j=B+(PermissionModulusWordOutput.wordBase s+w*j):=by change a+_=B+_;rw [ab,Nat.add_assoc]
    apply (below_view mid out b (monicBase.eval v+w*j) w power_.2 (by change a+w*j+w≤b;omega)).trans
    rw [loc];exact trans.trans got
end Paper7.NativeDfsLagrange.Original
#print axioms Paper7.NativeDfsLagrange.Original.measured
