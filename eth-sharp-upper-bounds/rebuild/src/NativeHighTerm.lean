import CanonicalLoop
import CanonicalRagged
import Paper7.NativeDfsLeafMaskFile
import Paper7.NativeDfsFileOperations

/-! Physical simultaneous scan of one monomial and a supplied high
assignment. It discards a killed monomial, not just a variable slot.
For a survivor, fixed variable positions are set to zero in a full
width residual mask. Monomial identity survives, including empty set. -/
namespace SharpETH.Compact.NativeHighTerm
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeDfsLeaf.MaskFile (takeBit choose)
open SharpUpper.Canonical.Loop (computes_trajectory)

structure State where
  T : List Bool
  F : List Bool
  S : List Bool
  bad : Bool
  acc : List Bool

def State.file (a : State) :=
  pair a.T (pair a.F (pair a.S (a.bad::a.acc)))

def State.next (a : State) : State :=
  if a.S.isEmpty then a else
    ⟨a.T.tail,a.F.tail,a.S.tail,
      a.bad || (a.F.headD false && a.S.headD false),
      a.acc++[!a.T.headD false && a.S.headD false]⟩

private theorem head_ {α : Type} {src xs : α→List Bool} (p : Prints src xs) :
    Prints src (fun a=>[(xs a).headD false]) := by
  let x := fun a=> (xs a).headD false
  let tail_ := fun a=> (xs a).tail
  have padded : Prints src (fun a=>x a::tail_ a) := by
    apply (p.ifEmpty (constant src [false]) p).congr
    intro a
    cases h : xs a <;> simp [x,tail_,h]
  exact padded.then_ (takeBit x tail_)

private theorem tail_ {α : Type} {src xs : α→List Bool} (p : Prints src xs) :
    Prints src (fun a=>(xs a).tail) := by
  let x := fun a=> (xs a).headD false
  let t := fun a=> (xs a).tail
  have padded : Prints src (fun a=>x a::t a) := by
    apply (p.ifEmpty (constant src [false]) p).congr
    intro a
    cases h : xs a <;> simp [x,t,h]
  exact padded.then_ (dropOne x t)

theorem state_step : Prints (fun a : State=>false::a.file)
    (fun a=>a.S.isEmpty::a.next.file) := by
  let src := fun a : State=>false::a.file
  have base : Prints src State.file := dropOne (fun _=>false) State.file
  let T := base.first
  let F := base.second.first
  let S := base.second.second.first
  let state := base.second.second.second
  have old := state.then_ (takeBit State.bad State.acc)
  have acc := state.then_ (dropOne State.bad State.acc)
  have u := head_ T
  have v := head_ F
  have w := head_ S
  have newBad : Prints src (fun a=>[a.bad || (a.F.headD false && a.S.headD false)]) := by
    apply (choose old (constant src [true])
      (choose v w (constant src [false]))).congr
    intro a
    cases a.bad <;> cases a.F.headD false <;> cases a.S.headD false <;> rfl
  have appended : Prints src (fun a=>a.acc++[!a.T.headD false && a.S.headD false]) := by
    apply (acc.append (choose u (constant src [false]) w)).congr
    intro a
    cases a.T.headD false <;> rfl
  have body := (tail_ T).both ((tail_ F).both ((tail_ S).both (newBad.append appended)))
  have stop : Prints src (fun a=>[a.S.isEmpty]) := by
    apply (S.ifEmpty (constant src [true]) (constant src [false])).congr
    intro a
    cases a.S <;> rfl
  have next : Prints src (fun a=>a.next.file) := by
    apply (choose stop base body).congr
    intro a
    cases h : a.S <;> simp [State.next,State.file,h]
  exact stop.append next

structure Job where
  T : List Bool
  F : List Bool
  S : List Bool
  Tlen : T.length=S.length
  Flen : F.length=S.length

def Job.source (a : Job) := pair a.T (pair a.F a.S)
def Job.start (a : Job) : State := ⟨a.T,a.F,a.S,false,[]⟩

def scan (s : State) : Nat→State
  | 0 => s
  | n+1 => (scan s n).next

theorem scan_suffix (s : State) (j : Nat) : (scan s j).S = s.S.drop j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scan,State.next]
    have hh := ih
    cases h : (scan s j).S with
    | nil =>
      have empty : s.S.length≤j := List.drop_eq_nil_iff.mp (hh.symm.trans h)
      simpa only [h,List.isEmpty_nil,if_true] using
        h.trans (List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le empty)).symm
    | cons a l =>
      have same : ((scan s j).S).tail=s.S.drop (j+1) := by rw [ih,List.tail_drop]
      simp only [h,List.isEmpty_cons] at same ⊢
      exact same

private theorem stateLength (a : State) : a.file.length =
    2*a.T.length+2*a.F.length+2*a.S.length+a.acc.length+4 := by
  have one (b c : List Bool) : (pair b c).length=2*b.length+1+c.length :=
    SharpUpper.Canonical.pair_length b c
  simp only [State.file,one,List.length_cons]
  omega

private theorem nextBound (a : State) : a.next.file.length≤a.file.length := by
  by_cases s : a.S.isEmpty
  · simp [State.next,s]
  · rw [State.next,if_neg s,stateLength,stateLength]
    have pos : 0<a.S.length := by
      cases e:a.S with
      | nil => simp [e] at s
      | cons b w => simp
    simp only [List.length_tail,List.length_append,List.length_singleton]
    omega

theorem scan_room (s : State) (j : Nat) : (scan s j).file.length≤s.file.length := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (nextBound _).trans ih

theorem completes (a : Job) :
    scan a.start (a.S.length+1) =
      ⟨[],[],[],(List.zipWith (· && ·) a.F a.S).any id,
        List.zipWith (fun t s=>!t && s) a.T a.S⟩ := by
  have next_iter (s : State) (n : Nat) : scan s.next n = scan s (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [scan,ih]
  have go (s : State) (t : s.T.length=s.S.length) (f : s.F.length=s.S.length) :
      scan s (s.S.length+1) =
      ⟨[],[],[],s.bad || (List.zipWith (· && ·) s.F s.S).any id,
        s.acc++List.zipWith (fun t u=>!t && u) s.T s.S⟩ := by
    generalize h : s.S.length=n
    induction n generalizing s with
    | zero =>
      have z : s.S=[] := List.length_eq_zero_iff.mp h
      have tt : s.T=[] := List.length_eq_zero_iff.mp (t.trans h)
      have ff : s.F=[] := List.length_eq_zero_iff.mp (f.trans h)
      cases s
      simp_all [scan,State.next]
    | succ n ih =>
      cases s with
      | mk T F S bad acc =>
      cases S with
      | nil => simp at h
      | cons x xs =>
      cases T with
      | nil => simp at t
      | cons y ys =>
      cases F with
      | nil => simp at f
      | cons z zs =>
      simp only [List.length_cons,Nat.succ.injEq] at h t f
      let st : State := ⟨ys,zs,xs,bad || (z&&x),acc++[!y&&x]⟩
      have concl := ih st t f h
      rw [←next_iter]
      rw [show (State.mk (y::ys) (z::zs) (x::xs) bad acc).next=st by rfl,concl]
      simp only [List.zipWith, List.any_cons, id_eq,st,List.append_assoc,List.singleton_append,Bool.or_assoc]
  simpa only [Job.start,Bool.false_or,List.nil_append] using go a.start a.Tlen a.Flen

def Job.output (a : Job) :=
  (List.zipWith (· && ·) a.F a.S).any id ::
    List.zipWith (fun t s=>!t && s) a.T a.S

/-- The returned flag is true exactly for killed monomials. This same
ordinary execution consumes the entire three physical masks. -/
theorem computes_term : Computes Job.source Job.output := by
  let N := fun a : Job=>a.S.length+1
  let tr := fun (a : Job) j=>(scan a.start j).file
  have step : Computes (fun p : Σ a,Fin (N a)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (state_step.reindex (fun p : Σ a,Fin (N a)=>scan p.1.start p.2.val)).computes.congr
    intro ⟨a,j⟩
    have h : (scan a.start j.val).S.isEmpty = decide (j.val+1=N a) := by
      rw [scan_suffix, Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
      have le:=j.isLt
      change a.S.length≤j.val ↔ j.val+1=a.S.length+1
      change j.val<a.S.length+1 at le
      omega
    simpa only [tr,scan] using congrArg (fun b=>b::((scan a.start j.val).next).file) h
  have loop := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=1) (e:=1)
    (by intro a; simp only [N,tr,scan,stateLength,Job.start,List.length_nil,one_mul,pow_one];omega)
    (by intro a j _; exact (scan_room a.start j).trans (by simp [tr,scan])) step
  let src := copy Job.source
  have start : Prints Job.source (fun a=>tr a 0) :=
    src.first.both (src.second.first.both (src.second.second.both (constant _ [false])))
  have out : Prints (fun a=>tr a (N a)) Job.output := by
    have e (a : Job) : tr a (N a) = pair [] (pair [] (pair [] a.output)) := by
      dsimp only [tr,N]
      rw [completes]
      rfl
    exact ((copy (fun a=>tr a (N a))).congr e).second.second.second
  exact (start.computes.then_ loop).then_ out.computes

#print axioms state_step
#print axioms computes_term
end SharpETH.Compact.NativeHighTerm



