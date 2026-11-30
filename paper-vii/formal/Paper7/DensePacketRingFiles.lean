import Paper7.NativeValueFactorBank
import Paper7.MainUniformRecordBatch
import Paper7.MainUniformSumDispatch

/-! Finite extension-ring arithmetic with a variable truncation degree
and source precision. The sums below read actual indexed ring words. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeValueOracle.Factors MainUniform MainUniform.Numbers
open scoped BigOperators
attribute [local irreducible] Computes Prints

abbrev Out {α : Type} (src : α → Files.Word) (s w e : α → ℕ) (v : (x : α) → Element (s x) (w x) (e x)) :=
  Computes src (fun x => block (s x) (w x) (e x) (v x))

theorem operation {α : Type} {src : α → Files.Word} (s w e : α → ℕ) (mul_ : Bool)
    (a b : (x : α) → Element (s x) (w x) (e x))
    (header : Computes src (fun x => head (s x) (w x) (e x)))
    (left : Out src s w e a) (right : Out src s w e b) :
    Out src s w e (fun x => NativeDfsGroup.combine mul_ (a x) (b x)) := by
  let ctx := fun x => pair (head (s x) (w x) (e x)) (pair (block (s x) (w x) (e x) (a x)) (block (s x) (w x) (e x) (b x)))
  have c := copy ctx
  exact (header.both (left.both right)).then_ (RingFiles.computed mul_ s w e a b c.first c.second.first c.second.second).computes

structure Sum extends Bank where
  positive : 0 < N

namespace Sum
def file (p : Sum) := pair (head p.s p.w p.ell) (pair (tally p.N) (pair (block p.s p.w p.ell 0) p.toBank.file))
def f (p : Sum) (j : ℕ) : Element p.s p.w p.ell := if h : j < p.N then p.factor ⟨j,h⟩ else 0
def accum (p : Sum) (j : ℕ) := ∑ z ∈ Finset.range j, p.f z
def frame (p : Sum) (j : ℕ) := pair p.file (pair (tally j) (block p.s p.w p.ell (p.accum j)))
abbrev Live := SumDispatch.Item (fun p : Sum => p.N)
def src (z : Live) := z.1.frame z.2.val

theorem step : Computes src (fun z => decide (z.2.val+1=z.1.N)::z.1.frame (z.2.val+1)) := by
  have ctx := (copy src).computes
  let arg := fun z : Live => (⟨z.1.toBank,z.2⟩ : NativeValueOracle.Factors.At)
  have get := (ctx.first.second.second.second.both ctx.second.first).then_ (reader.computes.reindex arg)
  have plus_ := operation (fun z : Live => z.1.s) (fun z => z.1.w) (fun z => z.1.ell) false
    (fun z => z.1.accum z.2.val) (fun z => z.1.factor z.2) ctx.first.first ctx.second.second get
  have next := plus (show N src (fun z => z.2.val) from ctx.second.first) (const src 1)
  apply ((equals next ctx.first.second.first).append (ctx.first.both (next.both plus_))).congr
  intro z
  simp only [frame,accum,Finset.sum_range_succ,f,dif_pos z.2.isLt,NativeDfsGroup.combine,if_false,Bool.false_eq_true,
    List.cons_append,List.nil_append]

theorem computed : Out file (fun p => p.s) (fun p => p.w) (fun p => p.ell) (fun p => ∑ i, p.factor i) := by
  have sz (p : Sum) (j : ℕ) (valid : j ≤ p.N) : (p.frame j).length ≤ 12*(p.file.length+1)^1 := by
    simp only [frame,file,Product.pair_size,RingFiles.width,tally,List.length_replicate,pow_one];omega
  have len (p : Sum) : p.N ≤ 1*(p.file.length+1)^1 := by
    simp only [file,Product.pair_size,tally,List.length_replicate,Nat.one_mul,pow_one];omega
  have start : Prints file (fun p => p.frame 0) := by
    apply ((copy file).both ((constant file []).both (copy file).second.second.first)).congr
    intro p; simp only [frame,accum,Finset.range_zero,Finset.sum_empty,tally,List.replicate_zero]
  have finish : Prints (fun p : Sum => p.frame p.N) (fun p => block p.s p.w p.ell (∑ i, p.factor i)) := by
    apply (copy _).second.second.congr
    intro p
    change block p.s p.w p.ell (p.accum p.N) = _
    rw [accum,← Fin.sum_univ_eq_sum_range]
    simp only [f,dif_pos (Fin.isLt _)]
  exact Loops.bounded file _ (fun p => p.N) frame Sum.positive 12 1 sz 1 1 len start finish step
end Sum

variable {α : Type} {src : α → Files.Word} (s w ell n : α → ℕ)
variable (f : (x : α) → Fin (n x) → Element (s x) (w x) (ell x))

theorem sum_file (header : Computes src (fun x => head (s x) (w x) (ell x)))
    (zero_ : Out src s w ell (fun _ => 0)) (count : N src n)
    (item : Out (SumDispatch.key src (n:=n)) (s ∘ Sigma.fst) (w ∘ Sigma.fst) (ell ∘ Sigma.fst) (fun z => f z.1 z.2)) :
    Out src s w ell (fun x => ∑ i, f x i) := by
  let flag := fun x => decide (0 < n x)
  apply PermissionBridgeOrdinary.cases_file src _ flag (lt_ (const src 0) count)
  · let Inc := {x : α // flag x = false}; let pr : Inc → α := Subtype.val
    apply (zero_.reindex pr).congr
    intro x
    have z : n x.val = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false x.property)
    have inst : IsEmpty (Fin (n x.val)) := by rw [z]; infer_instance
    simp only [Function.comp_apply,Finset.univ_eq_empty,Finset.sum_empty]; rfl
  · let Inc := {x : α // flag x = true}; let pr : Inc → α := Subtype.val
    let bank := fun x : Inc => (⟨⟨s x.val,w x.val,ell x.val,n x.val,f x.val⟩,of_decide_eq_true x.property⟩ : Sum)
    have data_ := Records.joined_ src n (fun x i => block (s x) (w x) (ell x) (f x i)) count item
    have values : Computes (src ∘ pr) (fun x => (bank x).data) := by
      apply (data_.reindex pr).congr
      intro x
      simp only [Bank.data,List.ofFn_eq_map,List.flatMap_def]
      rfl
    have zero := zero_.reindex pr
    have width_ := zero.then_ (copy _).length_.computes
    have tape : Computes (src ∘ pr) (Sum.file ∘ bank) :=
      (header.reindex pr).both ((count.reindex pr).both (zero.both
        ((width_.congr (fun x => congrArg tally (RingFiles.width ..))).both values)))
    exact tape.then_ (Sum.computed.reindex bank)

end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.sum_file
