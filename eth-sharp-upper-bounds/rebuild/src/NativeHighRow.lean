import NativeHighTermMeaning
import CanonicalContextMap

/-! A real scan of all monomials in one polynomial row under a supplied
high assignment. Only surviving full-width masks are emitted, in
original order; duplicates retained to preserve exact integer counts. -/
namespace SharpETH.Compact.NativeHighRow
open Paper7 NativeDfsControl.Files ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose takeBit)
open SharpUpper.Canonical.Loop
open SharpETH.Compact.NativeHighTerm
open SharpUpper.Canonical (encodeList serial frame pair_length frame_length)
open SharpUpper.Canonical.Physical.CPCursor
  (escapedHead escapedTail head_exact tail_exact)

structure Job where
  n : Nat
  T : Finset (Fin n)
  F : Finset (Fin n)
  ts : List (Finset (Fin n))

def Job.src (a : Job) := pair (mask a.T) (pair (mask a.F) (encodeList mask a.ts))
def Job.out (a : Job) := serial ((restrictTerms a.ts a.T a.F).map mask)

structure Tick where
  a : Job
  acc : List Bool

def Tick.file (s : Tick) := pair s.a.src s.acc
def Tick.term (s : Tick) : Term := ⟨s.a.n,s.a.T,s.a.F,s.a.ts.headD ∅⟩
def Tick.advance (s : Tick) : Tick :=
  ⟨⟨s.a.n,s.a.T,s.a.F,s.a.ts.tail⟩,
    if s.a.ts.isEmpty then s.acc else
      if Disjoint s.term.S s.a.F then s.acc++pair (mask (s.term.S\s.a.T)) [] else s.acc⟩

theorem step : Computes (fun s : Tick=>false::s.file)
    (fun s=>s.a.ts.isEmpty::s.advance.file) := by
  let src := fun s : Tick=>false::s.file
  let b : Prints src Tick.file := dropOne (fun _=>false) Tick.file
  let left := b.first
  let T := left.first
  let F := left.second.first
  let rem := left.second.second
  let a := b.second
  let body := fun s : Tick=>bodyAfterTag mask s.a.ts
  have cut : Prints src body := by
    obtain ⟨D,o,f,C,e,clk,h⟩ := dropOne (fun s : Tick=>headTag s.a.ts) body
    apply rem.then_ (show Prints (fun s : Tick=>encodeList mask s.a.ts) body from ?_)
    exact ⟨D,o,f,C,e,clk,by intro s; change f (CircuitLanguages.Fields.word (encodeList mask s.a.ts)) = _; rw [tag_exact]; exact h s⟩
  have stop : Prints src (fun s=>[s.a.ts.isEmpty]) := by
    apply (cut.ifEmpty (constant src [true]) (constant src [false])).congr
    intro ⟨⟨n,t,f,ts⟩,acc⟩
    cases ts <;> simp [body,bodyAfterTag,frame_length]
  have first0 := cut.then_ (escapedHead.prints.reindex body)
  have first : Prints src (fun s=>mask s.term.S) := by
    let zeros := T.then_ (substitute (fun s : Tick=>mask s.a.T) (fun _=>[false]))
    have z : Prints src (fun s=>mask (∅ : Finset (Fin s.a.n))) := by
      apply zeros.congr
      intro s
      simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap]
    apply (cut.ifEmpty z first0).congr
    intro ⟨⟨n,t,f,ts⟩,acc⟩
    cases ts with
    | nil => rfl
    | cons r rest =>
      have pos : (bodyAfterTag mask (r::rest)).length≠0 := by simp [bodyAfterTag,frame_length]
      simpa only [body,Tick.term,List.headD_cons,if_neg pos] using head_exact (mask r) (encodeList mask rest)
  have tail0 := cut.then_ (escapedTail.prints.reindex body)
  have tail_ : Prints src (fun s=>encodeList mask s.a.ts.tail) := by
    apply (cut.ifEmpty (constant src [false]) tail0).congr
    intro ⟨⟨n,t,f,ts⟩,acc⟩
    cases ts with
    | nil => rfl
    | cons r rest =>
      have pos : (bodyAfterTag mask (r::rest)).length≠0 := by simp [bodyAfterTag,frame_length]
      simpa only [body,List.tail_cons,if_neg pos] using tail_exact (mask r) (encodeList mask rest)
  have tagged := (T.both (F.both first)).computes.then_ (exact_term.reindex Tick.term)
  let kill := fun s : Tick=>decide (¬Disjoint s.term.S s.a.F)
  let residual := fun s : Tick=>mask (s.term.S\s.a.T)
  have killed : Computes src (fun s=>[kill s]) := tagged.then_ (takeBit kill residual).computes
  have data : Computes src residual := tagged.then_ (dropOne kill residual).computes
  have appended := a.computes.append (data.both (constant src []).computes)
  have new : Computes src (fun s=>s.advance.acc) := by
    have inner := Computes.selectEmpty
      (killed.then_ (substitute (fun s : Tick=>[kill s]) (fun b=>if b then [true] else [])).computes)
      appended a.computes
    apply (Computes.selectEmpty cut.computes a.computes inner).congr
    intro ⟨⟨n,t,f,ts⟩,acc⟩
    cases ts with
    | nil => rfl
    | cons r rest =>
      by_cases h : Disjoint r f <;>
        simp [Tick.advance,Tick.term,kill,residual,body,bodyAfterTag,frame_length,h]
  exact stop.computes.append ((T.both (F.both tail_)).computes.both new)

def Job.prefix (a : Job) (j : Nat) := serial ((restrictTerms (a.ts.take j) a.T a.F).map mask)
def Job.stage (a : Job) (j : Nat) : Tick := ⟨⟨a.n,a.T,a.F,a.ts.drop j⟩,a.prefix j⟩

private theorem advance_stage (a : Job) (j : Nat) :
    (a.stage j).advance = a.stage (j+1) := by
  by_cases h : j<a.ts.length
  · have e : a.ts.drop j = a.ts[j] :: a.ts.drop (j+1) := List.drop_eq_getElem_cons h
    have cat := List.take_succ_eq_append_getElem h
    unfold Job.stage
    rw [e]
    by_cases hit : Disjoint a.ts[j] a.F
    · simp only [Tick.advance,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,if_false,
        Tick.term,List.headD_cons,if_pos hit]
      congr 1
      simp only [Job.prefix,cat,restrictTerms,List.filter_append,List.filter_cons,List.filter_nil,
        decide_eq_true hit,if_true,List.map_append,List.map_cons,List.map_nil,serial,List.flatMap_append,
        List.flatMap_singleton]
      rfl
    · simp only [Tick.advance,List.tail_cons,List.isEmpty_cons,Bool.false_eq_true,if_false,
        Tick.term,List.headD_cons,if_neg hit]
      congr 1
      simp only [Job.prefix,cat,restrictTerms,List.filter_append,List.filter_cons,List.filter_nil,
        decide_eq_false hit,Bool.false_eq_true,if_false,List.append_nil]
  · have h₁ : a.ts.length≤j := Nat.le_of_not_gt h
    have h₂ : a.ts.length≤j+1 := Nat.le_succ_of_le h₁
    simp [Job.stage,Job.prefix,Tick.advance,List.drop_eq_nil_iff.mpr h₁,
      List.drop_eq_nil_iff.mpr h₂,List.take_of_length_le h₁,List.take_of_length_le h₂]

private theorem length_mask {n : Nat} (T : Finset (Fin n)) : (mask T).length=n := by
  simp [mask]

private theorem len_pair (x y : List Bool) : (pair x y).length=2*x.length+1+y.length :=
  pair_length x y

private theorem tape_bound (a : Job) (j : Nat) :
    (a.stage j).file.length≤(a.stage 0).file.length+
      a.ts.length*(2*a.n+1) := by
  have count : (restrictTerms (a.ts.take j) a.T a.F).length≤a.ts.length := by
    unfold restrictTerms
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simp [List.length_take])
  have r := serial_bound ((restrictTerms (a.ts.take j) a.T a.F).map mask) a.n
    (by intro w hw; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw; exact (length_mask u).le)
  rw [List.length_map] at r
  have x := r.trans (Nat.mul_le_mul_right _ count)
  have tail := encode_drop_le (@mask a.n) a.ts j
  simp only [Job.stage,Tick.file,Job.src,len_pair,length_mask,List.drop_zero]
  have z : (a.prefix 0).length=0 := rfl
  change (a.prefix j).length≤_ at x
  omega

private theorem start_sizes (a : Job) : a.n+a.ts.length≤(a.stage 0).file.length := by
  have f := SharpUpper.Canonical.encodeList_length (@mask a.n) a.ts
  simp only [Job.stage,Tick.file,Job.src,len_pair,length_mask,List.drop_zero]
  omega

theorem computes_restricted_row : Computes Job.src Job.out := by
  let count := fun a : Job=>a.ts.length+1
  let xs := fun (a : Job) j=>(a.stage j).file
  have raw_step : Computes (fun p : Σ a,Fin (count a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=count p.1)::xs p.1 (p.2.val+1)) := by
    apply (step.reindex (fun p : Σ a,Fin (count a)=>p.1.stage p.2.val)).congr
    intro ⟨a,i⟩
    change (a.stage i.val).a.ts.isEmpty::(a.stage i.val).advance.file = _
    rw [advance_stage]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.ts.drop i.val=[] ↔ i.val+1=count a
    rw [List.drop_eq_nil_iff]
    have h := i.isLt
    dsimp [count] at *
    omega
  obtain ⟨B,e,poly⟩ : PolyBound (fun u=>u+1+u*(2*u+1)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul
  have loop := computes_trajectory count xs (fun _=>Nat.zero_lt_succ _) (B:=B) (e:=e)
    (by intro a; have h:=start_sizes a; have d:=poly (xs a 0).length; dsimp only at d; change a.ts.length+1≤_
        change a.n+a.ts.length≤(xs a 0).length at h; omega)
    (by intro a j _
        let u:=(a.stage 0).file.length
        have h:=start_sizes a
        have x:=tape_bound a j
        have cap : a.ts.length*(2*a.n+1)≤u*(2*u+1) :=
          Nat.mul_le_mul (by dsimp [u];omega) (by dsimp [u];omega)
        exact x.trans ((Nat.add_le_add_left cap _).trans
          ((by omega : u+u*(2*u+1)≤u+1+u*(2*u+1)).trans (poly u)))) raw_step
  have start : Prints Job.src (fun a=>xs a 0) :=
    (copy Job.src).both (constant Job.src [])
  have finish : Prints (fun a=>xs a (count a)) Job.out := by
    apply ((copy (fun a=>xs a (count a))).second).congr
    intro a
    simp [count,Job.stage,Job.prefix,Job.out,List.take_of_length_le (Nat.le_succ _)]
  exact (start.computes.then_ loop).then_ finish.computes

#print axioms step
#print axioms computes_restricted_row
end SharpETH.Compact.NativeHighRow


