import Paper7.NormalBarrierSparseWalshCITapeBinaryCap
import Paper7.NormalBarrierSparseWalshCITapeTypedSort

/-! After sorting, an ordinary short worker retains the first K rows
of each consecutive key. Its binary counter saturates at the cap,
including the zero cap, and resets at a key change. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Quota
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers

structure State where
  key:Word
  w:ℕ
  n:Fin (2^w)
structure Row where
  key:Word
  w:ℕ
  cap:Fin (2^w)
  payload:Word
def initial:State:=⟨[],0,⟨0,by decide⟩⟩
def store (s:State):=Files.pair s.key (Files.pair (tally s.w) (SignedGroup.word s.w s.n.val))
def file (r:Row):=Files.pair r.key (Files.pair (tally r.w) (Files.pair (SignedGroup.word r.w r.cap.val) r.payload))
def carry (s:State) (r:Row):=if s.key=r.key then s.n.val%2^r.w else 0
theorem fits (s:State) (r:Row):carry s r<2^r.w:=by unfold carry;split;exact Nat.mod_lt _ (Nat.two_pow_pos _);exact Nat.two_pow_pos _
def keep (s:State) (r:Row):=decide (carry s r<r.cap.val)
def amount (s:State) (r:Row):=if carry s r<r.cap.val then carry s r+1 else carry s r
theorem small (s:State) (r:Row):amount s r<2^r.w:=by
  unfold amount;split
  · have lim:=r.cap.isLt;omega
  · exact fits s r
def next_ (s:State) (r:Row):State:=⟨r.key,r.w,⟨amount s r,small s r⟩⟩
def output (s:State) (r:Row):=if keep s r then Scratch.Map.record r.payload else []
def spec:TapeFold.Spec State Row:=⟨store,file,fun _=>[],next_,output,fun _=>[]⟩

theorem machine:TapeFold.Ordinary spec := by
  let src:=TapeFold.pair spec
  let n:=fun a:State×Row=>a.1.n.val;let w:=fun a:State×Row=>a.2.w
  let c:=fun a:State×Row=>carry a.1 a.2
  have all_:Computes src src:=(copy src).computes
  have sw:N src (fun a=>a.1.w):=all_.first.second.first
  have w_:N src w:=all_.second.second.first
  have k:Computes src (fun a=>a.2.key):=all_.second.first
  have match_:=MeasurementVector.equal_ (show Computes src (fun a=>a.1.key) from all_.first.first) k
  have old:Words.Out src (fun a=>a.1.w) (fun a=>(n a:ℤ)):=all_.first.second.second
  have wide:=BinaryCap.extend sw w_ old (fun a=>a.1.n.isLt)
  have cur:Words.Out src w (fun a=>(c a:ℤ)):=by
    apply (Loops.choose match_ wide (Taylor.zero_ src _ w_)).congr
    intro a;by_cases eq_:a.1.key=a.2.key
    · simp only [c,carry,eq_,if_true,decide_true,Int.cast_natCast,encode_cast];exact (NativeBinary.low_mod _ _).symm
    · simp [c,carry,eq_]
  have lim:Words.Out src w (fun a=>(a.2.cap.val:ℤ)):=all_.second.second.second.first
  have take_:Computes src (fun a=>[keep a.1 a.2]):=BinaryOrder.less_ src w c _ (fun a=>fits a.1 a.2) (fun a=>a.2.cap.isLt) cur lim
  have one:Words.Out src w (fun _=>(1:ℤ)):=by
    apply (SignedTape.power w_ (const src 0)).congr;intro a;simp
  have up:Words.Out src w (fun a=>((c a+1:ℕ):ℤ)):=by
    apply (Words.arithmetic src w _ _ .add cur one).congr;intro a;simp [Words.operation]
  have out:Words.Out src w (fun a=>(amount a.1 a.2:ℤ)):=by
    apply (Loops.choose take_ up cur).congr;intro a
    by_cases h:carry a.1 a.2<a.2.cap.val <;>simp [c,amount,keep,h]
  have emit_:Computes src (fun a=>output a.1 a.2):=Loops.choose take_ (TapeGroup.boxed all_.second.second.second.second) (constant src []).computes
  exact ⟨(constant _ []).computes,k.both (w_.both out),emit_,(constant _ []).computes⟩

end Paper7.NormalBarrier.SparseWalshCI.Quota
#print axioms Paper7.NormalBarrier.SparseWalshCI.Quota.machine

