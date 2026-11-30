import Paper7.NormalBarrierResidueFiles
import Paper7.NormalBarrierOwnedHistogram
import Paper7.QuadraticVerifierSelectedIndex

/-! Every coefficient of the returned truncated root is read and XORed
into its actual residue bucket. The output is a full p-bit bucket row,
with ordinary polynomial time in the supplied complete coefficient file. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.BucketFile
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery
open scoped BigOperators Classical
attribute [local irreducible] Prints Computes

theorem equal_numbers {α : Type} {s : α→Word} {x y : α→ℕ}
    (a : Num s x) (b : Num s y) : Flag s (fun q=>decide (x q=y q)) := by
  apply ((a.both b).then_ (WordCompare.equal.reindex (fun q=>(tally (x q),tally (y q))))).congr
  intro q
  apply congrArg (fun v=>[v])
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    simpa only [tally,List.length_replicate] using congrArg List.length h
  · intro h;rw [h]

structure Input where
  p : ℕ
  positive : 0<p
  coefficients : Word
def Input.source (a : Input) : Word:=pair (tally a.p) a.coefficients
def Input.count (a : Input) (r : ℕ) : ℕ:=
  ∑j:Fin a.coefficients.length,if (j.val%a.p=r) ∧ a.coefficients[j.val]?.getD false=true then 1 else 0
def Input.bit (a : Input) (r : ℕ) := decide (a.count r%2=1)
def Input.row (a : Input) : Word:=List.ofFn (fun r:Fin a.p=>a.bit r.val)
abbrev Bucket:=Σa:Input,Fin a.p
abbrev Cell:=Σa:Bucket,Fin a.1.coefficients.length
def bucketSource (a : Bucket) : Word:=pair a.1.source (tally a.2.val)
def cellSource (a : Cell) : Word:=pair (bucketSource a.1) (tally a.2.val)

theorem selected : Flag cellSource (fun a=>decide (a.2.val%a.1.1.p=a.1.2.val) &&
    a.1.1.coefficients[a.2.val]?.getD false) := by
  let s:=cellSource
  have p:Num s (fun a=>a.1.1.p):=(copy s).first.first.first
  have r:Num s (fun a=>a.1.2.val):=(copy s).first.second
  have j:Num s (fun a=>a.2.val):=(copy s).second
  have mod_:=ResidueFiles.remainder j p (fun a=>a.1.1.positive)
  have bit_:Flag s (fun a=>a.1.1.coefficients[a.2.val]?.getD false):=
    at_bit (copy s).first.first.second j
  exact ChoiceGrid.and_ (equal_numbers mod_ r) bit_

theorem count : Num bucketSource (fun a=>a.1.count a.2.val) := by
  have one:Num cellSource (fun a=>if (a.2.val%a.1.1.p=a.1.2.val) ∧
      a.1.1.coefficients[a.2.val]?.getD false=true then 1 else 0):=by
    apply (NativeDfsLeaf.MaskFile.choose selected (constant cellSource (tally 1))
      (constant cellSource (tally 0))).congr
    intro a
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    split_ifs <;>rfl
  exact ChoiceGrid.sum_file _ (copy bucketSource).first.second.length_ one

theorem bit : Flag bucketSource (fun a=>a.1.bit a.2.val) :=
  equal_numbers (ResidueFiles.remainder count (constant bucketSource (tally 2)) (fun _=>by decide))
    (constant bucketSource (tally 1))

theorem row : Prints Input.source Input.row :=
  vector Input.source Input.p (fun a r=>a.bit r.val) (copy Input.source).first bit

def value (b : Bool) : Bit:=QuadraticVerifier.SelectedIndex.bitEquiv b

theorem parity (n : ℕ) : value (decide (n%2=1))=(n:Bit) := by
  apply ZMod.val_injective
  have bound:=Nat.mod_lt n (by decide:0<2)
  change (if decide (n%2=1) then (1:Bit) else 0).val=(n:Bit).val
  by_cases h:n%2=1
  · norm_num [Bit,h]
    decide
  · have z:n%2=0:=by omega
    simp [z]

theorem exact_row (a : Input) (r : ℕ) :
    value (a.bit r)=∑j:Fin a.coefficients.length,
      if j.val%a.p=r then value (a.coefficients[j.val]?.getD false) else 0 := by
  rw [Input.bit,parity,Input.count,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases same:j.val%a.p=r <;>cases a.coefficients[j.val]?.getD false <;>
    simp [same,value,QuadraticVerifier.SelectedIndex.bitEquiv,QuadraticVerifier.GateRows.bit]

end Paper7.NormalBarrier.Isolation.BucketFile
#print axioms Paper7.NormalBarrier.Isolation.BucketFile.row
#print axioms Paper7.NormalBarrier.Isolation.BucketFile.exact_row
