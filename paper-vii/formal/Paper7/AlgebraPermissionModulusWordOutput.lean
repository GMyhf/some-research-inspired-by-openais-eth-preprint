import Paper7.AlgebraPermissionModulusMachine
import Paper7.AlgebraPermissionModulusLift
import Paper7.NativeBinaryPackBit

/-! Print the selected monic coefficients as complete working-width
words on the same physical tape as the generator, with every upper
bit explicitly cleared. The source is the original edge count. -/
namespace Paper7.PermissionModulusWordOutput
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat PermissionModulusSchedule
  PermissionModulusFlag PermissionModulusOriginal PermissionModulusMachine PermissionModulusTest
  QuadraticVerifier.RankReduction.Tape
def wordBase (s:ℕ):=base s+width s+1
def wordBaseT (s:Term h):Term h:=((baseT s).plus (widthT s)).plus (.constant 1)
def widenT (s w:Term h):Family h:=
  let d:=wordBaseT s;let a:=baseT s
  .each ((widthT s).plus (.constant 1)) (bitTemplate w.up (a.up.plus index) (d.up.plus (w.up.times index)))
def allT (s w:Term h):Family h:=.seq (PermissionModulusMachine.allT s) (widenT s w)
theorem widened (s w:Term h) (v:Fin h→ℕ):(widenT s w).rows v=
    (List.range (width (s.eval v)+1)).flatMap (fun i=>bitRows (w.eval v) (base (s.eval v)+i) (wordBase (s.eval v)+w.eval v*i)):=by
  simp only [widenT,Family.rows,bit_template,wordBaseT,Term.plus,Term.times_value,Term.eval,Bin.eval,Term.lifted,
    index,extend,Fin.lastCases_last,address,width_value,wordBase]

theorem values (s w:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let S:=s.eval v;let W:=w.eval v;let out:=rows 0 m ((allT s w).rows v)
    ∀j,j<width S+1 → view out (wordBase S+W*j) W=encode W (TruncatedProbeMenu.reduce W ((PermissionModulusLift.lifted S).coeff j)):=by
  let S:=s.eval v;let W:=w.eval v;let d:=wordBase S
  let raw:=rows 0 m ((PermissionModulusMachine.allT s).rows v)
  let stage:=fun i=>bitRows W (base S+i) (d+W*i)
  let val:=fun i=>TruncatedProbeMenu.reduce W ((PermissionModulusLift.lifted S).coeff i)
  have each (i:ℕ) (hi:i<width S+1) (b:ℤ→Bool) (old:∀j:ℕ,j<d→b j=raw j):
      let out:=rows 0 b (stage i)
      (∀j:ℕ,j<d+W*i → out j=b j) ∧ view out (d+W*i) W=encode W (val i):=by
    have room:base S+i<d:=by dsimp only [d,wordBase];omega
    have bit_:=PermissionModulusMachine.result s v m i hi
    have loaded:b (base S+i:ℕ)=bit ((original S).coeff i):=(old _ room).trans bit_
    refine ⟨bit_old W (base S+i) (d+W*i) b,?_⟩
    rw [show rows 0 b (stage i)=rows 0 b (bitRows W (base S+i) (d+W*i)) from rfl,bit_word W _ _ b (room.trans_le (Nat.le_add_right _ _)),loaded]
    unfold val;rw [PermissionModulusLift.coeff]
    cases bit ((original S).coeff i) <;> simp only [NativeBoolean.bit,PermissionModulusLift.scalar,Bool.false_eq_true,if_false,if_true,map_zero,map_one]
  dsimp only;simp only [allT,Family.rows,widened,rows_append]
  exact (PermissionWordOutputs.scan W d (width S+1) raw stage val each).2

@[irreducible] def machineFamily:Family 2:=allT (.var 0) (.var 1)
theorem physical:∃C h:ℕ,∀s w N:ℕ,s≤N → w≤N → ∀m:ℤ→Bool,∃t,t≤C*(N+1)^h ∧
    let F:=machineFamily;let v:Fin 2→ℕ:=![s,w]
    let R:=run F.machine (F.boot v m) t
    let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (2+F.recordPrinter.scratch)).slot 3) z 0
    let f:=PermissionModulusLift.lifted s
    f.Monic ∧ f.natDegree=4*Nat.clog 2 (max 2 s) ∧ Irreducible (f.map PermissionCoordinateUnramified.red) ∧
      (∀j,j<width s+1 → view out (wordBase s+w*j) w=encode w (TruncatedProbeMenu.reduce w (f.coeff j))) ∧
      F.machine.table[code (read R)]=none:=by
  let F:=machineFamily;obtain ⟨C,h,exec_⟩:=F.physical;refine ⟨C,h,?_⟩
  intro s w N hs hw m;let v:Fin 2→ℕ:=![s,w]
  obtain ⟨t,ht,done_,halt⟩:=exec_ v N (by intro i;fin_cases i <;> first | exact hs | exact hw) m
  refine ⟨t,ht,PermissionModulusLift.monic s,PermissionModulusLift.natDegree s,PermissionModulusLift.irreducible s,?_,halt⟩
  rw [funext done_,show F=allT (.var 0) (.var 1) from by unfold F machineFamily;rfl]
  exact values (.var 0) (.var 1) v m
#print axioms physical
end Paper7.PermissionModulusWordOutput
