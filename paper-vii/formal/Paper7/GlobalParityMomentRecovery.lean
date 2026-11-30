import Paper7.GlobalParityMomentOrders
import Paper7.GlobalParityMomentLastFlag

/-! On the original answers, every true flag is at an order at most
the witness count, and the flag at the positive witness count is true.
The ordinary reader therefore emits the exact count, also for the
empty support and for the witness represented by field zero. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files NativeBinary GlobalParityBinaryTower GlobalParityHankel PermissionFixedPhysicalMap
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def readings (V:Verifier) (q:Task):Replies:=
  ⟨level q.n,q.t,by have:=q.ambiguity;omega,fun r=>moment (pts V q.x q.n) r.val⟩
def mass (V:Verifier) (q:Task):ℕ:=Fintype.card (yes V q.x q.n)
def responseFile (V:Verifier) (q:Task):=Files.pair q.file (transcript (level q.n) (readings V q).values)
theorem flag_read (q:Replies) {j:ℕ} (hj:j<q.t):memory q.flags (j:ℕ)=(leading ⟨q,⟨j,hj⟩⟩).regular:=by
  have len:q.flags.length=q.t:=List.length_ofFn
  rw [memory_at _ ⟨j,len ▸ hj⟩]
  simp [Replies.flags,regularAt]
theorem bounded_flag (V:Verifier) (q:Task) (j:ℕ) (hj:j<(readings V q).t) (on:memory (readings V q).flags (j:ℕ)=true):
    j<mass V q:=by
  rw [flag_read _ hj] at on
  have nonsing:(hankel (pts V q.x q.n) (j+1)).det≠0:=of_decide_eq_true on
  exact largest _ (distinct_ V q.x q.n q.pos) (j+1) nonsing
theorem last_regular (V:Verifier) (q:Task) (cap:mass V q≤q.t) (pos:0<mass V q):
    memory (readings V q).flags (mass V q-1:ℕ)=true:=by
  let a:=pts V q.x q.n;let c:=mass V q
  have room:c-1<(readings V q).t:=by change c-1<q.t;change c≤q.t at cap;change 0<c at pos;omega
  rw [flag_read _ room];apply decide_eq_true
  change (hankel a (c-1+1)).det≠0
  rw [Nat.sub_add_cancel pos]
  exact decisive a (distinct_ V q.x q.n q.pos)
theorem incoming (V:Verifier):Prints (responseFile V) (fun q=>(readings V q).file):=by
  have root_:Prints (responseFile V) Task.file:=(copy (responseFile V)).first
  have nums:Prints (responseFile V) (fun q=>tuple (readings V q).ns):=by
    apply tuple_written;intro j;fin_cases j
    · exact root_.then_ (dyadic_from Task.file Task.n Task.pos (numbers 0))
    · exact root_.then_ (numbers 1)
  exact nums.both (copy (responseFile V)).second
abbrev Promised (V:Verifier):={q:Task//mass V q≤q.t}
theorem recovered_count (V:Verifier):Computes (fun q:Promised V=>responseFile V q.val)
    (fun q=>NativeJetBinaryPower.binary (mass V q.val)):=by
  have flags_:=((incoming V).computes.then_ (orders_file.reindex (readings V))).reindex (fun z:Promised V=>z.val)
  have measured:Prints (fun z:Promised V=>(readings V z.val).flags) (fun z=>tally (mass V z.val)):=by
    apply largest_file
    · intro z;change mass V z.val≤(List.ofFn _).length;rw [List.length_ofFn];exact z.property
    · intro z j hj on
      exact bounded_flag V z.val j ((List.length_ofFn : (readings V z.val).flags.length=(readings V z.val).t) ▸ hj) on
    · intro z pos;exact last_regular V z.val z.property pos
  exact flags_.then_ (binary_from _ _ measured).computes
#print axioms bounded_flag
#print axioms recovered_count
end Paper7.GlobalParityMoment
end
