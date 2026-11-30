import Paper7.NormalBarrierSparseWalshCITapeDuplexHost
import Paper7.NormalBarrierSparseWalshCITapeDuplexReply

/-! A whole short-state stream computation from one ordinary binary
input. The clock is linear in the number of events, multiplied by
the actual local state size and the actual local subroutine time. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Duplex
open WordSimulation.MultiTape QuotientRecovery QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Exchange
open QuotientRecovery.Collection.Stream (worker)
structure Signal where
  emit:Bool
  bit:Bool
  take:Bool
  stop:Bool
  state:Word
def empty:Signal:=⟨false,false,false,false,[]⟩
def Signal.body (v:Signal):Word:=v.emit::v.bit::v.take::v.stop::v.state
def Signal.ask (v:Signal) (x:Word) (p:ℤ):Word:=(media x p 1)::(media x p 0)::v.take::v.stop::v.state
def Signal.file (v:Signal):Word:=box v.emit v.bit v.take v.stop v.state
def position (s:ℕ→Signal):ℕ→ℤ
  | 0=>0
  | j+1=>position s j+advance (s (j+1)).take
def text_ (s:ℕ→Signal):ℕ→Word
  | 0=>[]
  | j+1=>sent (s (j+1)).emit (s (j+1)).bit (text_ s j)
theorem volume (s:ℕ→Signal) (n:ℕ):(text_ s n).length≤n := by
  induction n with | zero=>rfl | succ n h=>exact (sent_size ..).trans (Nat.succ_le_succ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem run_all (D:Decider) (o:Fin D.k) (x:Word) (n L T:ℕ) (s:ℕ→Signal) (positive_:0<n)
    (initial_:s 0=empty) (small:∀j≤n,(s j).state.length≤L)
    (terminal:∀j,0<j→j≤n→((s j).stop=true ↔ j=n))
    (local_:∀j<n,∃t≤T,∃W,FileCall.Returns D o (Fields.word (true::(s j).ask x (position s j)))
      (Fields.word (true::(s (j+1)).body)) t W) :
    let P:=22+n*(116*(L+5)+28*T+32)+n+2
    ∃u≤P,FileCall.Returns (device D o) (port D o) (Fields.word x) (Fields.word (text_ s n)) u u := by
  let m:=worker D o
  let input:=(device D o).initial (Fields.word x)
  let start:=fun j=>snapshot m 12 m.entry_ (s j).file 0 x (position s j) (text_ s j) (text_ s j).length
  let status:=fun j=>snapshot m 30 m.entry_ (s j).file 9 x (position s j) (text_ s j) (text_ s j).length
  let cost:=116*(L+5)+28*T
  have begin_:Walk m input (start 0) 22:=by dsimp only [input,start,position,text_];rw [initial_];exact setup D o x
  have next (j:ℕ) (h:j<n):∃u≤cost+21,Walk m (start j) (status (j+1)) u:=by
    let curr:=s j;let end_:=s (j+1);let i:=position s j;let y:=text_ s j
    obtain ⟨t,ct,W,exec⟩:=local_ j h
    obtain ⟨u,cu,r,real,stop⟩:=invoke D o (curr.ask x i) end_.body t W exec x y i y.length
    have dim₁:(curr.ask x i).length≤L+4:=by simp only [Signal.ask,List.length_cons,curr];have:=small j (by omega);omega
    have dim₂:end_.body.length≤L+4:=by simp only [Signal.body,List.length_cons,end_];have:=small (j+1) (by omega);omega
    have price:=cu.trans (Controller.charge _ _ t (L+4) dim₁ dim₂)
    have boot_:=refresh m curr.emit curr.bit curr.take curr.stop curr.state x y i y.length
    have reply:=respond m r end_.emit end_.bit end_.take end_.stop end_.state x y i stop
    refine ⟨12+u+9,by dsimp [cost];omega,?_⟩
    exact @trans m (start j) (snapshot m 19 r end_.file 0 x i y y.length) (status (j+1)) (12+u) 9 (trans boot_ real) reply
  have more (j:ℕ) (off:(s j).stop=false):Walk m (status j) (start j) 11:=by
    dsimp only [status,start,Signal.file];rw [off]
    exact resume m _ _ _ _ _ _ _
  have prefix_ (j:ℕ) (live:j<n):∃u≤22+j*(cost+32),Walk m input (start j) u:=by
    induction j with
    | zero=>exact ⟨22,by omega,begin_⟩
    | succ j ih=>
      obtain ⟨u,cu,first⟩:=ih (by omega)
      obtain ⟨v,cv,last⟩:=next j (by omega)
      have off:(s (j+1)).stop=false:=Bool.eq_false_iff.mpr (fun yes=>by have:=(terminal (j+1) (by omega) (by omega)).mp yes;omega)
      refine ⟨u+(v+11),?_,@trans m input (start j) (start (j+1)) u (v+11) first (@trans m (start j) (status (j+1)) (start (j+1)) v 11 last (more _ off))⟩
      rw [Nat.succ_mul];omega
  cases n with
  | zero=>omega
  | succ n=>
    obtain ⟨u,cu,previous⟩:=prefix_ n (by omega)
    obtain ⟨v,cv,last⟩:=next n (by omega)
    let end_:=s (n+1);let y:=text_ s (n+1);let i:=position s (n+1)
    have yes:end_.stop=true:=(terminal (n+1) (by omega) le_rfl).mpr rfl
    have close:Walk m (status (n+1)) (snapshot m 32 m.entry_ end_.file 9 x i y 0) (y.length+2):=by
      change Walk m (snapshot m 30 m.entry_ end_.file 9 x i y y.length) (snapshot m 32 m.entry_ end_.file 9 x i y 0) (y.length+2)
      dsimp only [Signal.file];rw [yes];exact rewind_output m _ _ _ _ _ _ _
    have all_:=@trans m input (start n) (snapshot m 32 m.entry_ end_.file 9 x i y 0) u (v+(y.length+2)) previous
      (@trans m (start n) (status (n+1)) (snapshot m 32 m.entry_ end_.file 9 x i y 0) v (y.length+2) last close)
    refine ⟨u+(v+(y.length+2)),?_,returned D o x y _ i 9 _ all_⟩
    have z:y.length≤n+1:=volume s (n+1)
    change _≤22+(n+1)*(cost+32)+(n+1)+2;rw [Nat.succ_mul];omega

end Paper7.NormalBarrier.SparseWalshCI.Duplex
#print axioms Paper7.NormalBarrier.SparseWalshCI.Duplex.run_all

