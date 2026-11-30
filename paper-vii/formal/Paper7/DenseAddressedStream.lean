import Paper7.DenseTaperedBatch
import Paper7.NativeDfsPacketCreationEntry

/-! A streamed sum over compact incident assignments can invoke a
source-addressed coefficient evaluator at each visited assignment. The
coefficient evaluator's running-time factor and the Boolean mask count
multiply, while the two workspace bounds remain polynomial. -/
noncomputable section
namespace Paper7.DensePacketRing
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open MainUniform MainUniform.Numbers
open scoped BigOperators

structure LocalSum where
  data : Files.Word
  s : ℕ
  w : ℕ
  ell : ℕ
  maskBits : ℕ
  factors : ℕ
  term : ℕ→Fin factors→Element s w ell
  fuel : ℕ
  fuel_pos : 0<fuel

namespace LocalSum
def problem (x : LocalSum) : Bare.Problem := ⟨x.data,x.s,x.w,x.ell,x.factors,x.maskBits⟩
def source (x : LocalSum) := x.problem.source
def gas (x : LocalSum) := (2^x.maskBits+1)*x.fuel
def all_ (x : LocalSum) := ∑h ∈ Finset.range (2^x.maskBits),∏j,x.term h j
def answer (x : LocalSum) := block x.s x.w x.ell x.all_
structure Call where
  x : LocalSum
  h : Fin (2^x.maskBits)
  j : Fin x.factors
def key (z : Call) := pair (pair z.x.data (MaskFile.mask z.x.maskBits z.h.val)) (tally z.j.val)
def reply (z : Call) := block z.x.s z.x.w z.x.ell (z.x.term z.h.val z.j)

abbrev Item {α : Type} (x : α→LocalSum) := (u : α) × Fin (2^(x u).maskBits) × Fin (x u).factors
def call_ {α : Type} (x : α→LocalSum) (z : Item x) : Call := ⟨x z.1,z.2.1,z.2.2⟩

theorem timed {α : Type} (x : α→LocalSum)
    (callback : Timed (key ∘ call_ x) (reply ∘ call_ x) (fun z=>(x z.1).fuel)) :
    Timed (source ∘ x) (answer ∘ x) (gas ∘ x) := by
  obtain ⟨D,k,A,a,entry⟩:=callback
  obtain ⟨M,o,B,b,run_⟩:=Bare.run D k
  let per:=fun n:ℕ=>A*(6*(n+1))^a
  let base:=fun n:ℕ=>B*(n+1)^b
  have fee:PolyBound (fun n=>base n+784*(n+1)*per n+256*per n) := by
    dsimp only [per,base]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,pay⟩:=fee
  refine ⟨M,o,C,d,?_⟩
  intro u
  let v:=x u
  let n:=v.problem.source.length
  let term:=fun h j=>if hj:j<v.factors then v.term h ⟨j,hj⟩ else 0
  have sizing:=Bare.source_extent v.problem
  change v.data.length+v.s+v.w+v.ell+v.factors+v.maskBits≤n at sizing
  have visit (h:ℕ) (hit:h<2^v.maskBits) (j:ℕ) (live:j<v.factors) :
      ∃t≤v.fuel*per n,FileCall.Returns D k
        (Fields.word (pair (pair v.data (MaskFile.mask v.maskBits h)) (tally j)))
        (Fields.word (block v.s v.w v.ell (term h j))) t (per n) := by
    obtain ⟨t,ht,ok⟩:=entry ⟨u,⟨h,hit⟩,⟨j,live⟩⟩
    simp only [Function.comp_apply,call_,key,reply] at ht ok
    let k0:=pair (pair v.data (MaskFile.mask v.maskBits h)) (tally j)
    have le:k0.length+1≤6*(n+1):=by
      simp only [k0,Product.pair_size,MaskFile.size,tally,List.length_replicate];omega
    have cap:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left le a)
    rw [show term h j=v.term h ⟨j,live⟩ by simp [term,live]]
    exact ⟨t,ht.trans (Nat.mul_le_mul_left v.fuel cap),space_mono ok cap⟩
  obtain ⟨t,ht,ok⟩:=run_ v.problem term (v.fuel*per n) (per n) visit
  have val_: (∑h ∈ Finset.range (2^v.maskBits),Product.total 1 (term h) v.factors)=v.all_ := by
    apply Finset.sum_congr rfl;intro h _
    rw [Product.total_eq,one_mul,←Fin.prod_univ_eq_prod_range]
    simp only [term,dif_pos (Fin.isLt _)]
  change t≤(2^v.maskBits+1)*(base n+784*(v.factors+1)*(v.fuel*per n)) at ht
  change FileCall.Returns M o _ (Fields.word (block v.s v.w v.ell (∑ h ∈ Finset.range (2^v.maskBits),Product.total 1 (term h) v.factors))) t (base n+256*per n) at ok
  rw [val_] at ok
  have cap : base n+784*(n+1)*per n+256*per n≤C*(n+1)^d:=pay n
  have lf:v.factors+1≤n+1:=by omega
  have pf:=Nat.mul_le_mul_right (per n) (Nat.mul_le_mul_left 784 lf)
  have smallF:base n≤v.fuel*base n:=Nat.le_mul_of_pos_left _ v.fuel_pos
  have price:base n+784*(v.factors+1)*(v.fuel*per n)≤v.fuel*(C*(n+1)^d):=by
    calc
      _ ≤ v.fuel*(base n+784*(v.factors+1)*per n) := by nlinarith only [smallF]
      _ ≤ v.fuel*(C*(n+1)^d) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨t,?_,space_mono ok (by change base n+256*per n≤C*(n+1)^d;omega)⟩
  change t≤((2^v.maskBits+1)*v.fuel)*(C*(n+1)^d)
  rw [Nat.mul_assoc];exact ht.trans (Nat.mul_le_mul_left _ price)

end LocalSum
end Paper7.DensePacketRing
#print axioms Paper7.DensePacketRing.LocalSum.timed
