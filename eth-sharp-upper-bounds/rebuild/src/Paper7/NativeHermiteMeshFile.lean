import Paper7.NativeHermiteMeshPayload
import Paper7.NativeHermiteOriginFile

/-! Produce the entire finite input to the integer Hermite machine
from the measured schedule fields. The powers grid and every signed
node and order word are manufactured in the same physical run. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open HermiteEmitter NativeDfsSchedule.Point.Menu NativeDfsNetwork.Scan NativePhysicalSlots.File NativePhysicalSlots.Stream
open NativeMesh NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Public PermissionBarePhysicalField
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def periodT:Term 7:=(Term.var 0).plus (.var 0)
def maximum:Term 7:=(Term.var 3).times (.var 2)
def fields:Fin 6→Term 7:=![periodT,maximum,.var 4,.var 6,.var 5,.var 1]
def wT:Term 7:=Family.Window.term fields Coefficients.precision
def limitT:Term 7:=(((NativeFamilyGuard.parameters 7).plus periodT).plus maximum).plus (wT.plus (.constant 2))
def buffer:Plan 7:=payload periodT maximum (.constant 0) limitT wT (.var 0) (.var 2) (.var 3)
def dataFields:Fin 6→Field 7:=fun i=>input (fields i)

theorem measures (a u h i j m:ℕ):Family.Window.args fields (dimensions a u h i j m)=
    Coefficients.args (2^(a+1)) (h*u) i m j a:=by
  funext k;fin_cases k
  · change 2^a+2^a=2^(a+1);rw [pow_succ];omega
  · change (Term.times _ _).eval _=h*u;rw [Term.times_value];rfl
  all_goals rfl

theorem enough_bits (a Q H m:ℕ) (pos:0<m):a<outputWidth Q H a*m:=by
  have b:a<heightExponent Q H a:=by
    unfold heightExponent
    exact lt_of_lt_of_le (by omega:a<a+H+2) (Nat.le_mul_of_pos_right _ (by omega))
  have room:=Nat.le_mul_of_pos_right (outputWidth Q H a) pos
  unfold outputWidth at *;omega

theorem source_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
    ∀(a u h:ℕ) (t:Points a u) (j:ℕ),0<count h t→
      f (RawFamily.binarySource (by decide:7≤252) (dimensions a u h t.val.val j (count h t)) [])=
      Coefficients.source (2^(a+1)) (h*u) a (coord a) (orderAt a u h) t.val.val j:=by
  let hk:6≤252:=by decide
  let fam:=PermissionExposedPublicPowers.family (.constant (k:=7) 0) limitT
  let last_:=PermissionExposedPublicPowers.top (.constant (k:=7) 0) limitT
  obtain ⟨D,o,f,A,e,clock,emits⟩:=physical (by decide:7≤252) fam (fieldFrame hk dataFields buffer) limitT last_
  refine ⟨D,o,f,A,e,clock,?_⟩;intro a u h t j pos
  let m:=count h t;let i:=t.val.val;let v:=dimensions a u h i j m;let Q:=2^(a+1);let H:=h*u
  let ns:=Coefficients.args Q H i m j a;let W:=outputWidth Q H a*m
  let ram:=rows 0 (memory []) (fam.rows v);let C:=last_.eval v;let U:=limitT.eval v
  have par:Family.Window.args fields v=ns:=measures ..
  have ww:wT.eval v=W:=by rw [wT,Family.Window.term_value,par];exact Coefficients.precision_value ..
  have p:periodT.eval v=Q:=congrFun par 0
  have mh:maximum.eval v=H:=congrFun par 1
  have limit:U=(NativeFamilyGuard.parameters 7).eval v+Q+H+(W+2):=by
    change _+periodT.eval v+maximum.eval v+(wT.eval v+2)=_;rw [p,mh,ww]
  have fit (z:Fin 7):v z<U:=by have hh:=NativeFamilyGuard.parameters_bound v z;omega
  have fits (z:Fin 6):ns z<U:=by
    fin_cases z
    · change Q<U;omega
    · change H<U;omega
    · exact fit 4
    · exact fit 6
    · exact fit 5
    · exact fit 1
  have nums (z:Fin 6):Exact (dataFields z) v ram C (ns z):=(congrFun par z) ▸ entered (fields z) v ram C
  have wd:a<W:=enough_bits a Q H m pos
  have grid:Powers ram 0 U C:=(power_grid (.constant 0) limitT v (memory [])).1
  have pk:=payload_ periodT maximum (.constant 0) limitT wT (.var 0) (.var 2) (.var 3) v ram C U a grid rfl p
    (by change maximum.eval v=H;exact mh) (ww ▸ wd.le) (ww ▸ ((Nat.zero_le _).trans_lt wd))
    le_rfl (p ▸ (fits 0).le) (mh ▸ (fits 1).le) (by rw [ww];omega)
  rw [ww,mh] at pk
  have out:=field_frame hk dataFields buffer U v ram C ns nums fits
  rw [show text_ U ram C buffer v=words W Q H (coord a) (orderAt a u h) from pk] at out
  have order_:orderAt a u h i=m:=chosen_order h t
  have full:=(Fields.word_bits _).symm.trans ((congrArg Fields.word ((emits v [] ((Nat.zero_le _).trans_lt (fits 0))).trans out)).trans (Fields.word_bits _))
  change f _=RawFamily.binarySource hk (Coefficients.args Q H i (orderAt a u h i) j a) (words (outputWidth Q H a*orderAt a u h i) Q H _ _)
  rw [order_];exact full
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.source_file
