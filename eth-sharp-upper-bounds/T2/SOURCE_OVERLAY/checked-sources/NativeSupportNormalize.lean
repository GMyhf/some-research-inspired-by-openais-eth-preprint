import NativeSupportScan

namespace SharpETH.Compact.NativeSupportNormalize
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory)
open NativeSupportScan

def records {n : Nat} (ts : List (Finset (Fin n))) := serial (ts.map mask)

theorem pair_cat (a b : List Bool) : SharpUpper.Canonical.pair a [] ++ b=pair a b := by
  change (SharpUpper.Canonical.unary a.length ++ (a++[])) ++ b =
    SharpUpper.Canonical.unary a.length ++ (a++b)
  simp [List.append_assoc]

theorem records_append {n : Nat} (xs ys : List (Finset (Fin n))) :
    records (xs++ys)=records xs ++ records ys := by simp [records,serial,List.flatMap_append]

theorem records_cons {n : Nat} (x : Finset (Fin n)) (xs : List (Finset (Fin n))) :
    records (x::xs)=pair (mask x) (records xs) := by
  simp [records,serial,pair_cat]

private theorem plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
  pair_length a b

structure Tick where
  n : Nat
  before : List (Finset (Fin n))
  rest : List (Finset (Fin n))
  acc : List Bool

def Tick.file (s : Tick) := pair (tally s.n) (pair (records s.before) (pair (records s.rest) s.acc))
def Tick.site (s : Tick) : Site := ⟨s.n,s.rest.headD ∅,s.before,s.rest.tail⟩
def Tick.advance (s : Tick) : Tick :=
  if s.rest.isEmpty then s else
    ⟨s.n,s.before++[s.rest.headD ∅],s.rest.tail,s.acc++s.site.output⟩

theorem step : Computes (fun s : Tick=>false::s.file) (fun s=>s.rest.isEmpty::s.advance.file) := by
  let src := fun s : Tick=>false::s.file
  have raw : Prints src Tick.file := dropOne (fun _=>false) Tick.file
  let size := raw.first
  let seen := raw.second.first
  let todo := raw.second.second.first
  let acc := raw.second.second.second
  have recordNil {n : Nat} (xs : List (Finset (Fin n))) : (records xs).length=0 ↔ xs=[] := by
    cases xs with
    | nil => simp [records,serial]
    | cons x xs => simp [records_cons,plen]
  have stop : Prints src (fun s=>[s.rest.isEmpty]) := by
    apply (todo.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    cases s.rest <;> simp [recordNil]
  have pad : Prints src (fun s=>pair (mask s.site.key) (records s.site.later)) := by
    have blank := size.then_ (substitute (fun s : Tick=>tally s.n) (fun _=>[false]))
    have zeros : Prints src (fun s=>mask (∅ : Finset (Fin s.n))) := by
      apply blank.congr
      intro s
      simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap,tally]
    apply (todo.ifEmpty (zeros.both (constant src [])) todo).congr
    intro s
    cases h : s.rest with
    | nil => simp [h,Tick.site,records,serial]
    | cons r rs =>
      have pos : (records (r::rs)).length≠0 := fun no=>List.cons_ne_nil _ _ ((recordNil _).mp no)
      change (if (records (r::rs)).length=0 then _ else records (r::rs)) = _
      rw [if_neg pos]
      simp [h,Tick.site,records_cons]
  have value := (pad.first.both (seen.both pad.second)).computes.then_ (actual_candidate.reindex Tick.site)
  have push := seen.append (pad.first.both (constant src []))
  have live : Computes src (fun s=>pair (tally s.n)
      (pair (records (s.before++[s.rest.headD ∅])) (pair (records s.site.later) (s.acc++s.site.output)))) := by
    apply (size.computes.both (push.computes.both (pad.second.computes.both (acc.computes.append value)))).congr
    intro s
    rw [records_append,records_cons]
    rfl
  have out : Computes src (fun s=>s.advance.file) := by
    apply (SharpUpper.Canonical.Loop.Computes.selectEmpty todo.computes raw.computes live).congr
    intro s
    cases h:s.rest with
    | nil =>
      rw [if_pos ((recordNil _).mpr rfl),Tick.advance,if_pos (by simp [h])]
    | cons r rs =>
      have pos : (records (r::rs)).length≠0 := fun no=>List.cons_ne_nil _ _ ((recordNil _).mp no)
      rw [if_neg pos,Tick.advance,if_neg (by simp [h])]
      simp only [Tick.file,Tick.site,h]
  exact stop.computes.append out

structure Job where
  n : Nat
  ts : List (Finset (Fin n))

def Job.input (a : Job) := pair (tally a.n) (records a.ts)
def Job.atSite (a : Job) (j : Nat) : Site :=
  ⟨a.n,(a.ts.drop j).headD ∅,a.ts.take j,(a.ts.drop j).tail⟩
def Job.prefix (a : Job) (j : Nat) :=
  (List.range (min j a.ts.length)).flatMap (fun i=>(a.atSite i).output)
def Job.stage (a : Job) (j : Nat) : Tick := ⟨a.n,a.ts.take j,a.ts.drop j,a.prefix j⟩

theorem trajectory (a : Job) (j : Nat) : (a.stage j).advance=a.stage (j+1) := by
  by_cases h : j<a.ts.length
  · have e := List.drop_eq_getElem_cons h
    have r : (a.stage j).rest = a.ts[j] :: a.ts.drop (j+1) := e
    have same : (a.stage j).site = a.atSite j := rfl
    have he : (a.stage j).rest.isEmpty=false := by rw [r];rfl
    rw [Tick.advance,if_neg (by simp [he])]
    rw [same]
    have hk : (a.ts.drop j).headD ∅=a.ts[j] := by rw [e];rfl
    have ht : (a.ts.drop j).tail=a.ts.drop (j+1) := by rw [e];rfl
    have hacc : a.prefix (j+1)=a.prefix j ++ (a.atSite j).output := by
      unfold Job.prefix
      rw [min_eq_left (Nat.le_of_lt h),min_eq_left (Nat.succ_le_iff.mpr h),
        List.range_succ,List.flatMap_append,List.flatMap_singleton]
    change Tick.mk a.n (a.ts.take j++[(a.ts.drop j).headD ∅]) (a.ts.drop j).tail _ = _
    rw [hk,ht]
    unfold Job.stage
    rw [hacc,List.take_succ_eq_append_getElem h]
  · have le : a.ts.length≤j := Nat.le_of_not_gt h
    have he : (a.stage j).rest.isEmpty=true := by
      change (a.ts.drop j).isEmpty=true
      rw [List.drop_eq_nil_iff.mpr le];rfl
    rw [Tick.advance,if_pos he]
    simp [Job.stage,Job.prefix,List.take_of_length_le le,List.take_of_length_le (Nat.le_succ_of_le le),
      List.drop_eq_nil_iff.mpr le,List.drop_eq_nil_iff.mpr (Nat.le_succ_of_le le),
      min_eq_right le,min_eq_right (Nat.le_succ_of_le le)]

private theorem records_length {n : Nat} (xs : List (Finset (Fin n))) :
    (records xs).length=xs.length*(2*n+1) := by
  induction xs with
  | nil => simp [records,serial]
  | cons x xs ih => simp [records_cons,plen,mask,ih,Nat.succ_mul,Nat.add_comm]

private theorem site_length (s : Site) : s.output.length≤2*s.n+1 := by
  by_cases b : s.keep <;> simp [Site.output,b,serial,SharpUpper.Canonical.pair_length,mask]

private theorem prefix_size (a : Job) (j : Nat) :
    (a.prefix j).length≤a.ts.length*(2*a.n+1) := by
  have h (xs : List Nat) :
      (xs.flatMap (fun i=>(a.atSite i).output)).length≤xs.length*(2*a.n+1) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (site_length _) ih |>.trans_eq (Nat.add_comm ..)
  unfold Job.prefix
  exact (h _).trans (Nat.mul_le_mul_right _ (by simp))

private theorem all_sizes (a : Job) (j : Nat) :
    (a.stage j).file.length≤3*(a.stage 0).file.length+3 := by
  have t : (a.ts.take j).length≤a.ts.length := by simp
  have e : (a.ts.drop j).length≤a.ts.length := by simp
  have t' := Nat.mul_le_mul_right (2*a.n+1) t
  have e' := Nat.mul_le_mul_right (2*a.n+1) e
  have ps := prefix_size a j
  simp only [Job.stage,Tick.file,plen,tally,List.length_replicate,records_length,List.take_zero,
    List.drop_zero,List.length_nil,Nat.zero_mul]
  have z : (a.prefix 0).length=0 := by simp [Job.prefix]
  omega

theorem computes_row : Computes Job.input (fun a=>a.prefix a.ts.length) := by
  let N := fun a : Job=>a.ts.length+1
  let xs := fun (a : Job) j=>(a.stage j).file
  have step_ : Computes (fun p : Σ a,Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (step.reindex (fun p : Σ a,Fin (N a)=>p.1.stage p.2.val)).congr
    intro ⟨a,j⟩
    change (a.stage j.val).rest.isEmpty::(a.stage j.val).advance.file = _
    rw [trajectory]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.ts.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have lt:=j.isLt
    dsimp [N] at *
    omega
  have ready := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=3) (e:=1)
    (by
      intro a
      have h : a.ts.length≤(records a.ts).length := by
        rw [records_length]
        exact Nat.le_mul_of_pos_right _ (by omega)
      simp only [N,xs,Job.stage,Tick.file,plen,List.take_zero,List.drop_zero,pow_one]
      omega) (by
      intro a j _
      simpa [xs,pow_one,Nat.mul_add] using all_sizes a j) step_
  let p := copy Job.input
  have start : Prints Job.input (fun a=>xs a 0) :=
    (p.first.both ((constant Job.input []).both (p.second.both (constant Job.input [])))).congr
      (by intro a; simp [xs,Job.stage,Tick.file,Job.prefix,records,serial])
  have finish : Prints (fun a=>xs a (N a)) (fun a=>a.prefix a.ts.length) := by
    apply ((copy (fun a=>xs a (N a))).second.second.second).congr
    intro a
    change a.prefix (N a)=_
    unfold Job.prefix
    rw [min_eq_right (Nat.le_succ _),min_self]
  exact (start.computes.then_ ready).then_ finish.computes

#print axioms step
#print axioms computes_row
end SharpETH.Compact.NativeSupportNormalize



