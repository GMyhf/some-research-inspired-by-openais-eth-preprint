import Paper7.NativeDfsLagrangeModulus
import Paper7.NativeDfsPhysicalFields

noncomputable section
namespace Paper7.NativeDfsLagrange.Original
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open PermissionModulusSchedule PermissionCompanionPolynomial PermissionCoordinateInput NativeDfsRing NativePhysicalSlots.File
open PermissionJetRingRegisters Polynomial NativePhysicalSlots.Stream NativeDfsNetwork.Scan Public PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def n0 (s:ℕ):ℕ:=degree s-1
theorem dim (s:ℕ):degree s=n0 s+1:=by have p:0<degree s:=(capacity s).2.2.1;unfold n0;omega
theorem real_degree (s:ℕ):(PermissionModulusLift.lifted s).natDegree=n0 s+1:=(PermissionModulusLift.natDegree s).trans (dim s)
def upper:Term 5:=(PermissionModulusFlag.edgesT (.var 0)).minus (.constant 1)
def eT:Term 6:=(Term.constant 4).times index
def srcT:Term 6:=(NativeJetStore.sizeT (.var 1) (.var 2) eT).times (.var 3)
def cT:Term 6:=(Term.var 1).times eT
def numbers:Fin 5→Term 6:=![.var 1,.var 2,eT.minus (.constant 1),.var 3,.var 4]
def wordsT:Plan 6:=.seq (interval (.constant 0) srcT) (interval monicBase.up cT)
def wrapped:Plan 6:=fieldFrame (by decide:5≤252) (fun j=>input (numbers j)) wordsT
def writer:Plan 5:=chooseWidth powersBase bound upper wrapped

theorem sizes (s w ell N d:ℕ):
    let v:=params s w ell N d;let v':=extend v (log_ s)
    upper.eval v=edges s-1 ∧ eT.eval v'=degree s ∧ srcT.eval v'=NativeJetStore.size w ell (degree s)*N ∧
      cT.eval v'=w*degree s ∧ Family.Window.args numbers v'=![w,ell,n0 s,N,d]:=by
  let v:=params s w ell N d;let v':=extend v (log_ s)
  have be:eT.eval v'=degree s:=by rw [eT,Term.times_value,index_value];rfl
  refine ⟨?_,be,?_,?_,?_⟩
  · change (PermissionModulusFlag.edgesT (.var 0)).eval v-1=_
    rw [PermissionModulusFlag.edges_value];rfl
  · simp only [srcT,NativeJetStore.sizeT,Term.times_value];rw [show eT.eval (extend (params s w ell N d) (log_ s))=degree s from be];rfl
  · change ((Term.var 1).times eT).eval v'=w*_;rw [Term.times_value,be];rfl
  · funext i;fin_cases i
    · rfl
    · rfl
    · change eT.eval v'-1=n0 s;rw [be];rfl
    all_goals rfl

def samples (s w ell N:ℕ) (y:ℕ→AlgebraWord (PermissionModulusLift.lifted s) w ell):List Bool:=
  vectors w ell (degree s) N (fun j=>array _ (PermissionModulusLift.monic s) (real_degree s) (y j))

theorem original_source:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀(s w ell N d:ℕ) (y:ℕ→AlgebraWord (PermissionModulusLift.lifted s) w ell),
      f (RawFamily.binarySource (by decide:5≤252) (params s w ell N d) (samples s w ell N y))=
      RawFamily.binarySource (by decide:5≤252) ![w,ell,n0 s,N,d]
        (source _ (PermissionModulusLift.monic s) (real_degree s) N y):=by
  obtain ⟨D,o,g,A,h,time,emit⟩:=physical (by decide:5≤252) before writer bound top
  refine ⟨D,o,g,A,h,time,?_⟩;intro s w ell N d y
  let v:=params s w ell N d;let f:=PermissionModulusLift.lifted s
  let n:=n0 s;let E:=degree s;let T:=NativeJetStore.size w ell E*N
  let xs:=samples s w ell N y;let m:=rows 0 (memory xs) (before.rows v)
  let U:=bound.eval v;let K:=powersBase.eval v;let C:=top.eval v;let v':=extend v (log_ s)
  let nums:Fin 5→ℕ:=![w,ell,n,N,d];let a:=monicBase.eval v
  obtain ⟨src,mb,kb,ub⟩:=ceilings s w ell N d
  obtain ⟨up,_,bytes_,cword,ns⟩:=sizes s w ell N d
  change sourceMax.eval v=NativeJetStore.size w ell (width s)*N at src
  change a=sourceMax.eval v+PermissionModulusWordOutput.wordBase s at mb
  change K=a+w*(width s+1) at kb
  change U=K+(NativeFamilyGuard.parameters 5).eval v+width s+4 at ub
  change srcT.eval v'=T at bytes_
  change cT.eval v'=w*E at cword
  have sized_:xs.length=T:=vector_length ..
  have extfit:E≤width s:=(capacity s).2.1
  have small:T≤sourceMax.eval v:=by rw [show sourceMax.eval v=_ from src];exact Nat.mul_le_mul_right N (Nat.mul_le_mul_left w (Nat.mul_le_mul_left ell extfit))
  have fitc:w*E≤w*(width s+1):=Nat.mul_le_mul_left w (extfit.trans (Nat.le_succ _))
  have kbase:a+w*(width s+1)=K:=kb.symm
  have upos:0<U:=by rw [show U=_ from ub];omega
  have Kc:K≤C:=Nat.le_add_right ..
  have pfit (i:Fin 5):v i<U:=by have hstrict:=NativeFamilyGuard.parameters_bound v i;rw [show U=_ from ub];omega
  have wu:width s<U:=by rw [show U=_ from ub];omega
  have sg:sourceMax.eval v≤K:=by omega
  have ku:K≤U:=by rw [show U=_ from ub];omega
  obtain ⟨powers,keep,coef⟩:=measured s w ell N d xs
  have lengthSmall:upper.eval v<U:=by
    have edge:= (bounds s).2.1
    have larg:edges s≤width s:=by unfold PermissionModulusSchedule.width;omega
    rw [show upper.eval v=edges s-1 from up];omega
  have select_:=choose_width powersBase bound upper wrapped v m C powers lengthSmall
  rw [show upper.eval v=edges s-1 from up,log_width] at select_
  have input_:view m 0 T=xs:=by
    rw [←sized_];apply (view_congr m (memory xs) 0 xs.length ?_).trans (memory_view xs)
    intro j hj;rw [Nat.zero_add];exact keep j (hj.trans_le (sized_ ▸ small))
  let c:=fun j=>if h:j<n+1 then TruncatedProbeMenu.reduce w (coeffs f ⟨j,h⟩) else 0
  have getc:view m a (w*E)=words w (n+1) c:=by
    rw [show w*E=(n+1)*w from by rw [show E=n+1 from dim s,Nat.mul_comm]]
    apply NativeJetArrayFile.collected;intro i hi
    have low:i<E:=by rw [show E=n+1 from dim s];exact hi
    have result:=coef i (low.trans_le (extfit.trans (Nat.le_succ _)))
    simpa only [c,dif_pos hi,PermissionCompanionPolynomial.coeffs] using result
  have field':text_ U m C wordsT v'=source f (PermissionModulusLift.monic s) (real_degree s) N y:=by
    have v0:=interval_ (.constant (k:=6) 0) srcT U v' m C (bytes_ ▸ small.trans (sg.trans ku)) (by change 0+srcT.eval v'≤C;rw [show srcT.eval v'=T from bytes_];omega)
    have v1:=interval_ monicBase.up cT U v' m C (cword ▸ (fitc.trans ((Nat.le_add_left ..).trans (kbase ▸ ku)))) (by
      rw [show monicBase.up.eval v'=a from Term.lifted ..,show cT.eval v'=w*E from cword];omega)
    rw [show srcT.eval v'=T from bytes_,show (Term.constant (k:=6) 0).eval v'=0 from rfl,input_] at v0
    rw [show cT.eval v'=w*E from cword,show monicBase.up.eval v'=a from Term.lifted ..,getc] at v1
    apply (congrArg₂ (·++·) v0 v1).trans
    change xs++_=vectors w ell (n0 s+1) N _++_
    unfold xs samples;rw [dim s]
  have exacts (i:Fin 5):Exact (input (numbers i)) v' m C (nums i):=by
    have eq:(numbers i).eval v'=nums i:=congrFun ns i
    rw [←eq];apply entered
  have bounded (i:Fin 5):nums i<U:=by
    fin_cases i
    · exact pfit 1
    · exact pfit 2
    · change n0 s<U;unfold n0;omega
    · exact pfit 3
    · exact pfit 4
  have finish:=field_frame (by decide:5≤252) (fun i=>input (numbers i)) wordsT U v' m C nums exacts bounded
  rw [field'] at finish
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word ((emit v xs upos).trans (select_.trans finish))).trans (Fields.word_bits _))
end Paper7.NativeDfsLagrange.Original
#print axioms Paper7.NativeDfsLagrange.Original.original_source
