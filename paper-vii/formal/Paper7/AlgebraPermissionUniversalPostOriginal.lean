import Paper7.AlgebraPermissionUniversalPostprocess
import Paper7.AlgebraPermissionUniversalInstance

/-! For each actual original source instance, the same fixed bit machine
postprocesses its returned p-bit child to the binary number of models.
All numerical range and non-midpoint conditions follow from that
physical instance's own row, packet and column counts. -/
namespace Paper7.PermissionUniversalPostOriginal
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision SourceSeats SourceFormula DefinitionalCNF CNFCloning
  PermissionUniversalPostprocess PermissionUniversalSoft PermissionUniversalRight PermissionUniversalInstance
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem midpoint (k n:ℕ) (z:FinitePrecision.Word (k+n+1)) (small:2*z.valMinAbs.natAbs<2^(k+n+1)):
    z.val≠2^(k+n):=by
  intro eq
  have half:2^(k+n+1)/2=2^(k+n):=by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
  rw [ZMod.valMinAbs_def_pos,half,eq,if_pos le_rfl,Int.natAbs_natCast,pow_succ] at small
  omega

theorem words:∃C e:ℕ,∀(a k p:ℕ) (z:FinitePrecision.Word p) (m:ℤ→Bool),Input m a p z → k<p → 2*z.valMinAbs.natAbs<2^p →
    ∃t:ℕ,t≤C*(2*2^a+p+3)^e ∧
      let R:=run family.machine (family.boot (dims a p (p-1-k)) m) t
      let tape:=(RecordSource.Physical.Producer.rear (5+family.recordPrinter.scratch)).slot 3
      view (fun j=>R.tape tape j 0) (acc a p) (wordBits a+1)=
        BitStream.low (wordBits a+1) (PermissionUniversalDecode.read a k p z).toNat [] ∧
      family.machine.table[WordSimulation.MultiTape.code (read R)]=none:=by
  obtain ⟨C,e,runIt⟩:=PermissionUniversalPostprocess.physical
  refine ⟨C,e,?_⟩;intro a k p z m bits below small
  obtain ⟨n,rfl⟩:∃n:ℕ,p=k+n+1:=⟨p-1-k,by omega⟩
  rw [show k+n+1-1-k=n by omega]
  exact runIt a k n z m bits (midpoint _ _ z small)

variable {V:Type} [Fintype V] [DecidableEq V] (F:CNF V)

noncomputable abbrev K (p h dt:ℕ):ℕ:=PermissionUniversalWord.power (rows F) (label F) (assign F) (width F p h dt)

theorem actual_range (n p h dt:ℕ):
    K F p h dt<width F p h dt ∧ 2*(scalar F n p h dt).valMinAbs.natAbs<2^(width F p h dt):=by
  let G:=rows F
  let P:=width F p h dt
  have m:0<M F:=by dsimp [M,PermissionUniversalSchedule.mass];positivity
  have mesh':=PermissionUniversalSchedule.mesh (records F) (edges F)
  have prec:8*M F<P:=by dsimp [P,width];nlinarith only [m,mesh'.1,Nat.mul_le_mul_left (M F) mesh'.1]
  have pkt:=PermissionUniversalSize.packets (label F) (assign F)
  rw [size] at pkt
  have col:=PermissionUniversalSize.group_columns (label F) (assign F) (sideOwner G) (PermissionUniversalWord.old G P) ((label F) 0)
  rw [size] at col
  have cols:2*K F p h dt≤M F:=(Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans col
  have bound:=PermissionUniversalHeight.signed_height (offset F+2) (K F p h dt) (M F) (formula G)
    (PermissionUniversalFormula.boolean_rows G (PermissionUniversalSize.positive_occ F)) cols pkt (by omega) m
  have room:2^(4*M F+1)≤2^P:=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at room
  have small:2*((2:ℤ)^(K F p h dt)*soft (formula G) (edge (coeff (offset F+2)))).natAbs<2^P:=by omega
  constructor
  · change K F p h dt<P;omega
  · unfold scalar;rw [PermissionUniversalWord.nominal,PermissionUniversalDecode.center _ small]
    exact small

theorem original:∃C e:ℕ,∀{X:Type} [Fintype X] [DecidableEq X] (F:CNF X) (n p h dt:ℕ) (m:ℤ→Bool),Input m (offset F+2) (width F p h dt) (scalar F n p h dt) →
    ∃t:ℕ,t≤C*(2*2^(offset F+2)+width F p h dt+3)^e ∧
      let R:=run family.machine (family.boot (dims (offset F+2) (width F p h dt) (width F p h dt-1-K F p h dt)) m) t
      let tape:=(RecordSource.Physical.Producer.rear (5+family.recordPrinter.scratch)).slot 3
      view (fun j=>R.tape tape j 0) (acc (offset F+2) (width F p h dt)) (wordBits (offset F+2)+1)=
        BitStream.low (wordBits (offset F+2)+1) (Fintype.card {z:X→Bool // Holds F z}) [] ∧
      family.machine.table[WordSimulation.MultiTape.code (read R)]=none:=by
  obtain ⟨C,e,runIt⟩:=words
  refine ⟨C,e,?_⟩;intro X _ _ F n p h dt m bits
  have lim:=actual_range F n p h dt
  obtain ⟨t,ht,mem,halt⟩:=runIt (offset F+2) (K F p h dt) _ (scalar F n p h dt) m bits lim.1 lim.2
  have ans:=recovered F n p h dt
  change PermissionUniversalDecode.read _ (K F p h dt) _ _=_ at ans
  rw [ans,Int.toNat_natCast] at mem
  exact ⟨t,ht,mem,halt⟩

#print axioms actual_range
#print axioms original
end Paper7.PermissionUniversalPostOriginal
