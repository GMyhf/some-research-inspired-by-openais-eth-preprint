import Paper7.DNNFExplicitPinnedLayout
import Paper7.WordMemoryPublicRawFiles

/-! The sole input is the signed vertex word. Its measured length fixes the
side of the square. The printer searches that bounded public range and
emits the full indexed file from the input track and two constant cells. -/
namespace Paper7.DNNF.Explicit.PinnedFile
open WordSimulation WordSimulation.Bitonic.PublicTrace
open MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open PackedLog.Reply.PublicFile ReductionLanguages CircuitLanguages CircuitLanguages.Preparation

def candidates (len:Term k):ReadPlan k:=
  .each_ (len.plus (.constant 1)) (.when_ (.eq (index.times index) len.up)
    (layout index (len.up.plus (.constant 1)) len.up) .none_)

theorem selected (test:Test k) (a b:ReadPlan k) (v:Fin k→ℕ) (m:ℤ→Bool) [Decidable (test.holds v)]:
    (ReadPlan.when_ test a b).bits v m=if test.holds v then a.bits v m else b.bits v m:=by
  rw [ReadPlan.bits,choose_keys];split <;>rfl

theorem candidate_bits (len:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) {N:ℕ} [NeZero N] (length:len.eval v=N*N)
    (low:m (N*N+1:ℕ)=false) (high:m (N*N:ℕ)=true) (spin:Fin (N*N)→Bool)
    (input:∀x<N,∀y<N,m (x*N+y:ℕ)=spin (name N (Printed.vertex N (x,y)))):
    (candidates len).bits v m=file N spin:=by
  classical
  let W:=layout index (len.up.plus (.constant 1)) len.up
  have below : N<N*N+1:=by
    have l:=Nat.mul_le_mul_left N (NeZero.pos N);simpa only [Nat.mul_one,Nat.lt_succ_iff] using l
  have onlyN:((List.range (N*N+1)).flatMap (fun j=>if j=N then W.bits (extend v j) m else []))=W.bits (extend v N) m:=
    one_at (N*N+1) N below _
  rw [candidates,each_bits]
  change (List.range (len.eval v+1)).flatMap _=_
  rw [length]
  calc
    _=(List.range (N*N+1)).flatMap (fun j=>if j=N then W.bits (extend v j) m else []):=by
      apply List.flatMap_congr;intro j _
      rw [selected];simp only [Test.holds,Term.times_value,index_value,Term.lifted,length,
        mul_self_inj (Nat.zero_le j) (Nat.zero_le N)]
      split <;>rfl
    _=W.bits (extend v N) m:=onlyN
    _=file N spin:=layout_bits index _ _ (extend v N) m (index_value v N)
        (by change m (len.up.eval (extend v N)+1:ℕ)=false;rw [Term.lifted,length];exact low)
        (by simpa only [Term.lifted,length] using high) spin input

def lengthTerm:Term 1:=.var 0
def generator:Source 1:=combine (only (Static.constant lengthTerm true)) (candidates lengthTerm).asSource
def signs (N:ℕ) (spin:Fin (N*N)→Bool):ReductionLanguages.Input:=⟨N*N,spin⟩

set_option maxHeartbeats 1200000 in
theorem raw_file (N:ℕ) [NeZero N] (spin:Fin (N*N)→Bool):
    Raw.original generator (signs N spin)=file N spin:=by
  let x:=signs N spin
  let v:Fin 1→ℕ:=fun _=>N*N
  let m:=Streaming.sym false (Fields.bits x)
  let M:=writeRow 0 m (constantRow (N*N) true)
  have length:lengthTerm.eval v=N*N:=rfl
  have seed:result ((only (Static.constant lengthTerm true)).chunks v) m=(M,[]):=rfl
  have high:M (N*N:ℕ)=true:=(last_write m _).trans (read_constant ..)
  have same (i:ℕ) (h:i≠N*N):M i=m i:=other_write m _ i h
  have value (i:ℕ):m i=TrackLoad.valbit x i:=(TrackLoad.list_value x i).symm
  have low:M (N*N+1:ℕ)=false:=by
    rw [same _ (by omega),value];unfold TrackLoad.valbit
    exact dif_neg (by rintro ⟨_,h⟩;change N*N+1<N*N at h;omega)
  have input (p:ℕ) (hp:p<N) (q:ℕ) (hq:q<N):M (p*N+q:ℕ)=spin (name N (Printed.vertex N (p,q))):=by
    have h:=rank_lt N p q hp hq
    rw [same _ (Nat.ne_of_lt h),value]
    change (if z:0≤((p*N+q:ℕ):ℤ) ∧ ((p*N+q:ℕ):ℤ).toNat<N*N then spin ⟨_,z.2⟩ else false)=_
    rw [dif_pos (by exact ⟨Int.ofNat_zero_le _,h⟩)]
    exact congrArg spin (Fin.ext (name_at N p q hp hq).symm)
  have generated:=candidate_bits lengthTerm v M length low high spin input
  have pick:=ReadPlan.read_all (candidates lengthTerm) v M
  change result _ M=(M,(candidates lengthTerm).bits v M) at pick
  rw [generated] at pick
  change (result ((only (Static.constant lengthTerm true)).chunks v++(candidates lengthTerm).asSource.chunks v) m).2=_
  rw [joined,seed];exact congrArg Prod.snd pick

theorem uniform_file:∃C e :ℕ,PrintsWithin (Raw.machine generator) (Raw.port generator)
    (fun x=>Fields.word (Raw.original generator x)) (fun n=>C*(n+1)^e) ∧
    ∀N:ℕ,∀[NeZero N],∀spin:Fin (N*N)→Bool,Raw.original generator (signs N spin)=file N spin:=by
  obtain ⟨C,e,m⟩:=Raw.files generator
  exact ⟨C,e,m,fun N _ s=>raw_file N s⟩

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.uniform_file
