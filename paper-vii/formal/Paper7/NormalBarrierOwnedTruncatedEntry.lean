import Paper7.NormalBarrierOwnedEntryFile
import Paper7.NativeDfsLeafBareCost
import Paper7.NativeDfsLeafMaskSum
import Paper7.DensePacketRunningTime

/-! Sum every private assignment on the actual ordinary machine.
Each factor is an explicitly encoded Boolean choice between two
complete original-jet register words. The accepted owner weights are multiplied
inside this sum. The jet length is arbitrary and its precise exponential factor is 2^h+1. -/
noncomputable section
namespace Paper7.NormalBarrier.OwnedTruncatedEntry
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding
open CircuitBlocks.Boundary.BlockEntry
open scoped BigOperators
attribute [local irreducible] Prints Computes

structure Atom (s p ell n : ℕ) where
  test : Circuit (Fin n)
  no : Element s p ell
  yes : Element s p ell
def Atom.file {s p ell n : ℕ} (a : Atom s p ell n) : OwnedEntryFile.Atom n :=
  ⟨a.test,block s p ell a.no,block s p ell a.yes⟩
def Atom.value {s p ell n : ℕ} (a : Atom s p ell n) (x : Fin n→Bool) : Element s p ell :=
  if a.test.eval x then a.yes else a.no

structure Job where
  scale : ℕ
  precision : ℕ
  ell : ℕ
  ports : ℕ
  hidden : ℕ
  factors : ℕ
  atoms : Fin factors→Atom scale precision ell (ports+hidden)
  input : Fin ports→Bool
def Job.program (a : Job) : OwnedEntryFile.Program :=
  ⟨a.ports,a.hidden,a.factors,fun j=>(a.atoms j).file,a.input⟩
def Job.problem (a : Job) : Bare.Problem := ⟨a.program.data,a.scale,a.precision,a.ell,a.factors,a.hidden⟩
def Job.source (a : Job) := a.problem.source
def Job.term (a : Job) (h : Fin a.hidden→Bool) (j : Fin a.factors) :=
  (a.atoms j).value (Fin.append a.input h)
def Job.value (a : Job) := ∑h : Fin a.hidden→Bool,∏j,a.term h j
def Job.answer (a : Job) := block a.scale a.precision a.ell a.value
def Job.row (a : Job) (h j : ℕ) : Element a.scale a.precision a.ell :=
  if inside:j<a.factors then a.term (digits a.hidden h) ⟨j,inside⟩ else 0
def Job.query (a : Job) (h : Fin a.hidden→Bool) (j : Fin a.factors) : OwnedEntryFile.Query :=
  ⟨a.program,h,j⟩

theorem query_value (a : Job) (h : Fin a.hidden→Bool) (j : Fin a.factors) :
    (a.query h j).answer=block a.scale a.precision a.ell (a.term h j) := by
  change (if (a.atoms j).test.eval (Fin.append a.input h) then block a.scale a.precision a.ell (a.atoms j).yes
    else block a.scale a.precision a.ell (a.atoms j).no)=block a.scale a.precision a.ell (if (a.atoms j).test.eval (Fin.append a.input h)
      then (a.atoms j).yes else (a.atoms j).no)
  split <;>rfl

theorem actual_sum (a : Job) :
    (∑h∈Finset.range (2^a.hidden),Product.total 1 (a.row h) a.factors)=a.value := by
  have prod_ (h : ℕ) : Product.total 1 (a.row h) a.factors=∏j,a.term (digits a.hidden h) j := by
    rw [Product.total_eq,one_mul,←Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl;intro j _;exact dif_pos j.isLt
  simp_rw [prod_]
  rw [←Fin.sum_univ_eq_sum_range (fun h=>∏j,a.term (digits a.hidden h) j)]
  change (∑i : Fin (2^a.hidden),(fun bits=>∏j,a.term bits j) (digitOrder a.hidden i))=a.value
  exact (digitOrder a.hidden).sum_comp (fun bits=>∏j,a.term bits j)

theorem timed : DensePacketRing.Timed Job.source Job.answer (fun a=>2^a.hidden+1) := by
  have physical:=OwnedEntryFile.callback.computes
  unfold Computes at physical
  obtain ⟨D,d,A,e,entries⟩:=physical
  obtain ⟨Z,z,B,b,run_⟩:=Bare.run D d
  let each:=fun n:ℕ=>A*(6*(n+1))^e
  let base:=fun n:ℕ=>B*(n+1)^b
  have pe:PolyBound each:=(PolyBound.constant A).mul
    (((PolyBound.constant 6).mul (PolyBound.identity.add (PolyBound.constant 1))).pow e)
  have pb:PolyBound base:=⟨B,b,fun _=>le_rfl⟩
  have poly:PolyBound (fun n=>base n+784*(n+1)*each n+256*each n) :=
    (pb.add (((PolyBound.constant 784).mul (PolyBound.identity.add (PolyBound.constant 1))).mul pe)).add
      ((PolyBound.constant 256).mul pe)
  obtain ⟨C,c,pay⟩:=poly
  refine ⟨Z,z,C,c,?_⟩;intro a
  let n:=a.source.length
  have extent:=Bare.source_extent a.problem
  change a.program.data.length+a.scale+a.precision+a.ell+a.factors+a.hidden≤n at extent
  have callback (h : ℕ) (_ : h<2^a.hidden) (j : ℕ) (hj : j<a.factors) :
      ∃u≤each n,FileCall.Returns D d
        (Fields.word (pair (pair a.program.data (NativeDfsLeaf.MaskFile.mask a.hidden h)) (tally j)))
        (Fields.word (block a.scale a.precision a.ell (a.row h j))) u (each n) := by
    let σ:=digits a.hidden h
    let i:Fin a.factors:=⟨j,hj⟩
    let q:=a.query σ i
    have bits:List.ofFn σ=NativeDfsLeaf.MaskFile.mask a.hidden h:=(NativeBinary.low_digits ..).symm
    have key:q.key=pair (pair a.program.data (NativeDfsLeaf.MaskFile.mask a.hidden h)) (tally j) := by
      change pair (pair a.program.data (List.ofFn σ)) (tally j)=_
      rw [bits]
    have sz:q.key.length+1≤6*(n+1) := by
      rw [key];simp only [Product.pair_size,NativeDfsLeaf.MaskFile.size,Files.tally,List.length_replicate];omega
    have cost:A*(q.key.length+1)^e≤each n:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left sz _)
    obtain ⟨u,hu,ret⟩:=entries q
    have ret':FileCall.Returns D d (Fields.word q.key) (Fields.word q.answer) u (each n):=space_mono ret cost
    rw [key,query_value] at ret'
    have val_:a.row h j=a.term σ i:=dif_pos hj
    rw [←val_] at ret'
    exact ⟨u,hu.trans cost,ret'⟩
  obtain ⟨u,hu,ret⟩:=run_ a.problem a.row (each n) (each n) callback
  change FileCall.Returns Z z (Fields.word a.source)
    (Fields.word (block a.scale a.precision a.ell (∑h∈Finset.range (2^a.hidden),Product.total 1 (a.row h) a.factors))) u
    (base n+256*each n) at ret
  rw [actual_sum] at ret
  have bound:base n+784*(n+1)*each n+256*each n≤C*(n+1)^c:=pay n
  have nf:a.factors+1≤n+1:=by omega
  have factor:=Nat.mul_le_mul_right (each n) (Nat.mul_le_mul_left 784 nf)
  refine ⟨u,?_,space_mono ret ?_⟩
  · change u≤(2^a.hidden+1)*(C*(n+1)^c)
    exact hu.trans (Nat.mul_le_mul_left _ (by change base n+784*(a.factors+1)*each n≤C*(n+1)^c;omega))
  · change base n+256*each n≤C*(n+1)^c;omega

end Paper7.NormalBarrier.OwnedTruncatedEntry
#print axioms Paper7.NormalBarrier.OwnedTruncatedEntry.actual_sum
#print axioms Paper7.NormalBarrier.OwnedTruncatedEntry.timed
