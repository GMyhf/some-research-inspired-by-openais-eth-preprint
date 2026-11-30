import Paper7.NormalBarrierQuotientPhysicalDot
import Paper7.CircuitOracleCircuitDimensions
import Paper7.NormalBarrierQuotientWalshDegreeReader

/-! A fixed ordinary machine looks up an entry in an exponential Boolean
file. The first field is the real fixed-width, most-significant-first
address. The machine decodes it, then moves along the array one cell per
unit without rereading the array or rebuilding the long file. -/
namespace Paper7.NormalBarrier.QuotientRecovery.IndexedBit
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Relativized Counter WordSimulation.MultiTape NativeDfsControl
open CircuitEncoding

def fetch_ : Counter.Code 13 2 := ⟨0,1,fun p s=>if p=0 then
  if s.zero 10 then .move ⟨1,.stay,fun _=>.stay,some s.value⟩
  else .move ⟨0,.right,fun i=>if i=10 then .left else .stay,none⟩ else .stop⟩
def code := WidthReader.parser.thenDo (.ofCode fetch_)
def device := warm code
def port : Fin device.k := Counter.port 13
def state_ (z v : ℕ) (b : Bool) : Data 13 := ⟨z,WidthReader.regs v 0,[b]⟩

theorem skip (x : Input) (A : Word→Bool) (z j : ℕ) :
    tick fetch_ x A ((WidthReader.data z (j+1) 0).atPC 0)=(WidthReader.data (z+1) j 0).atPC 0 := by
  simp +decide [tick,fetch_,snapshot,Data.atPC,WidthReader.data,WidthReader.regs,edit,Move.int,displacement,emit]
  funext i;fin_cases i <;> simp +decide [Move.nat,WidthReader.regs]

theorem seek (x : Input) (A : Word→Bool) (z j : ℕ) :
    steps fetch_ x A ((WidthReader.data z j 0).atPC 0) j=(WidthReader.data (z+j) 0 0).atPC 0 := by
  induction j generalizing z with
  | zero=>rfl
  | succ j ih=>
    rw [show j+1=1+j by omega,add_steps]
    simp only [steps]
    rw [show 1+j=j+1 by omega,skip,ih]
    congr 2; omega

theorem at_bit (l t : Word) (b : Bool) (A : Word→Bool) :
    tick fetch_ (Fields.word (l++b::t)) A ((WidthReader.data l.length 0 0).atPC 0)=(state_ l.length 0 b).atPC 1 := by
  simp +decide [tick,fetch_,snapshot,Data.atPC,WidthReader.data,WidthReader.regs,state_,Tagged.at_first,edit,Move.int,Move.code,Move.nat,displacement,emit]

def source (k j : ℕ) (xs : Word) := Files.pair (Code.field k j) xs
def price (k j : ℕ) := WidthReader.price j k+1+(j+1)+1+4

theorem file (k j : ℕ) (xs : Word) (fit : j<2^k) (inside : j<xs.length) :
    ∃t≤price k j, FileCall.Returns device port (Fields.word (source k j xs)) (Fields.word [xs[j]]) t (price k j) := by
  let x:=Fields.word (source k j xs)
  let b:=xs[j]
  let pre:=Fields.unary k++Code.field k j
  let l:=pre++xs.take j
  let tail:=xs.drop (j+1)
  have prefix_ : pre.length=2*k+1 := by simp [pre,Fields.unary,Code.field_length];omega
  have size : l.length=2*k+1+j := by simp [l,prefix_,Nat.min_eq_left inside.le]
  have media : l++b::tail=source k j xs := by
    change (pre++xs.take j)++xs[j]::xs.drop (j+1)=_
    rw [List.append_assoc,List.getElem_cons_drop,List.take_append_drop]
    simp only [pre,source,Files.pair,Tagged.pairWord,Code.field_length,List.append_assoc]
  have first := CircuitScan.field_read k j xs (fun _=>false) fit
  have repr : source k j xs=Fields.unary k++(Code.field k j++xs) := by simp only [source,Files.pair,Tagged.pairWord,Code.field_length]
  rw [←repr] at first
  have last : Runs (.ofCode fetch_) x (fun _=>false) (WidthReader.data (2*k+1) j 0)
      (state_ (2*k+1+j) 0 b) (j+1) := by
    refine ⟨(1:Fin 2),j+1,le_rfl,?_,rfl⟩
    change tick fetch_ x _ (steps fetch_ x _ ((WidthReader.data (2*k+1) j 0).atPC 0) j)=_
    rw [seek]
    have hit:=at_bit l tail b (fun _=>false)
    rw [media,size] at hit;exact hit
  obtain ⟨t,ct,done_,home,output⟩ := warmed (run_join first last)
  change t≤price k j at ct
  exact ⟨t,ct,Files.space_mono (FileCall.from_clock device port _ _ t ⟨done_,home,output⟩) ct⟩

theorem budget (k j : ℕ) (fit : j<2^k) : price k j ≤ 2^k*(20*(k+1)+20) := by
  have p:=Nat.two_pow_pos k
  unfold price WidthReader.price;nlinarith [Nat.mul_le_mul_left k (show j+1≤2^k by omega)]

end Paper7.NormalBarrier.QuotientRecovery.IndexedBit
#print axioms Paper7.NormalBarrier.QuotientRecovery.IndexedBit.file
#print axioms Paper7.NormalBarrier.QuotientRecovery.IndexedBit.budget

