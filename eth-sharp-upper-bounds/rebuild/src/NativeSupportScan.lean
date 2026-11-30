import NativeSupportEquality
import CanonicalSerialMap

/-! For one actual candidate mask, clock every probe of the physical
length-framed row. Return exact odd multiplicity and whether any equal
support occurs. This is the inner collector for mod-2 normalization. -/
namespace SharpETH.Compact.NativeSupportScan
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm
open SharpUpper.Canonical (serial pair_length)
open SharpUpper.Canonical.Loop (computes_trajectory serial_bound)
open Paper7.NativeDfsLeaf.MaskFile (choose takeBit)

structure Job where
  n : Nat
  key : Finset (Fin n)
  ts : List (Finset (Fin n))

def Job.records (a : Job) := serial (a.ts.map mask)
def Job.src (a : Job) := pair (mask a.key) a.records
def Job.hits (a : Job) (j : Nat) := (a.ts.take j).countP (fun S=>decide (S=a.key))
def Job.answer (a : Job) := [decide (a.hits a.ts.length%2=1),decide (0<a.hits a.ts.length)]

structure Tick where
  a : Job
  parity : Bool
  seen : Bool

def Tick.src (s : Tick) := pair [s.parity,s.seen] s.a.src
def Tick.head (s : Tick) := s.a.ts.headD ∅
def Tick.hit (s : Tick) : Bool := decide (s.head=s.a.key)
def Tick.advance (s : Tick) : Tick :=
  if s.a.ts.isEmpty then s else
    ⟨⟨s.a.n,s.a.key,s.a.ts.tail⟩,xor s.parity s.hit,s.seen || s.hit⟩

theorem advance_bits : Computes (fun s : Tick=>false::s.src)
    (fun s=>s.a.ts.isEmpty::s.advance.src) := by
  let src := fun s : Tick=>false::s.src
  have p : Prints src Tick.src := dropOne (fun _=>false) Tick.src
  let flag := p.first
  let pair_ := p.second
  let key := pair_.first
  let rows := pair_.second
  have parity := flag.then_ (takeBit Tick.parity (fun s=>[s.seen]))
  have seen := flag.then_ (dropOne Tick.parity (fun s=>[s.seen]))
  have empty : Prints src (fun s=>[s.a.ts.isEmpty]) := by
    apply (rows.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    cases h : s.a.ts with
    | nil => simp [Job.records,h,serial]
    | cons t ts => simp [Job.records,h,serial,pair_length]
  have plen (a b : List Bool) : (pair a b).length=2*a.length+1+b.length :=
    pair_length a b
  have cat (a b : List Bool) : SharpUpper.Canonical.pair a []++b=pair a b := by
    change (SharpUpper.Canonical.unary a.length ++ (a++[])) ++ b =
      SharpUpper.Canonical.unary a.length ++ (a++b)
    simp [List.append_assoc]
  let tailRec := fun s : Tick=>serial (s.a.ts.tail.map mask)
  have reg : ∀s : Tick, s.a.ts≠[] → s.a.records=pair (mask s.head) (tailRec s) := by
    intro s nonempty
    cases h:s.a.ts with
    | nil => exact (nonempty h).elim
    | cons t ts => simp [Job.records,Tick.head,tailRec,h,serial,cat]
  have pad : Prints src (fun s=>pair (mask s.head) (tailRec s)) := by
    have blank : Prints src (fun s=>mask (∅ : Finset (Fin s.a.n))) := by
      apply (key.then_ (substitute (fun s : Tick=> mask s.a.key) (fun _=>[false]))).congr
      intro s
      simp [mask,List.ofFn_eq_map,←List.map_eq_flatMap]
    apply (rows.ifEmpty (blank.both (constant src [])) rows).congr
    intro s
    cases h:s.a.ts with
    | nil => change (if s.a.records.length=0 then pair (mask (∅ : Finset (Fin s.a.n))) [] else _) = _
             simp [Job.records,h,serial,Tick.head,tailRec]
    | cons t ts => have h' : s.a.ts≠[] := by simp [h]
                   rw [reg s h']
                   simp [plen]
  let eqJob := fun s : Tick=>NativeSupportEquality.Job.mk s.a.n s.head s.a.key
  have hit := (pad.first.both key).computes.then_ (NativeSupportEquality.computes_equal.reindex eqJob)
  let mid := fun s : Tick=>pair [s.hit] (pair [s.parity,s.seen] (pair (mask s.a.key) (tailRec s)))
  have ready : Computes src mid := hit.both (flag.both (key.both pad.second)).computes
  let m := copy mid
  let bit := m.first
  let oldP := m.second.first.then_ (takeBit Tick.parity (fun s=>[s.seen]))
  let oldS := m.second.first.then_ (dropOne Tick.parity (fun s=>[s.seen]))
  let notP := oldP.then_ (substitute (fun s : Tick=>[s.parity]) (fun b=>[!b]))
  have newP : Prints mid (fun s=>[xor s.parity s.hit]) := by
    apply (choose bit notP oldP).congr
    intro s
    cases s.hit <;> cases s.parity <;> rfl
  have newS : Prints mid (fun s=>[s.seen || s.hit]) := by
    apply (choose bit (constant mid [true]) oldS).congr
    intro s
    cases s.hit <;> cases s.seen <;> rfl
  have live := ready.then_ ((newP.append newS).both m.second.second).computes
  apply (empty.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty
    (rows.computes) p.computes live)).congr
  intro s
  cases h:s.a.ts with
  | nil => simp [Tick.advance,h,Job.records,serial]
  | cons t ts =>
    have nonzero : s.a.records.length≠0 := by
      rw [reg s (by simp [h]),plen]
      omega
    have live_ : s.a.ts.isEmpty=false := by simp [h]
    change false :: (if s.a.records.length=0 then s.src else _) =
      false :: s.advance.src
    rw [if_neg nonzero]
    unfold Tick.advance
    rw [if_neg (by simp [live_])]
    rfl

def Job.stage (a : Job) (j : Nat) : Tick :=
  ⟨⟨a.n,a.key,a.ts.drop j⟩,decide (a.hits j%2=1),decide (0<a.hits j)⟩

theorem one (a : Job) (j : Nat) : (a.stage j).advance=a.stage (j+1) := by
  by_cases h:j<a.ts.length
  · have e := List.drop_eq_getElem_cons h
    have hit : (a.stage j).hit=decide (a.ts[j]=a.key) := by
      change decide ((a.ts.drop j).headD ∅=a.key)=_
      rw [e];rfl
    have r : a.hits (j+1)=a.hits j+(if a.ts[j]=a.key then 1 else 0) := by
      unfold Job.hits
      rw [List.take_succ_eq_append_getElem h,List.countP_append]
      simp only [List.countP_singleton,decide_eq_true_eq]
    have nn : (a.stage j).a.ts.isEmpty=false := by
      change (a.ts.drop j).isEmpty=false
      rw [e];rfl
    have tail_ : (a.stage j).a.ts.tail = a.ts.drop (j+1) := by
      change (a.ts.drop j).tail=_
      rw [e];rfl
    rw [Tick.advance,if_neg (by simp [nn])]
    change Tick.mk ⟨a.n,a.key,(a.stage j).a.ts.tail⟩
      (xor (decide (a.hits j%2=1)) (a.stage j).hit)
      (decide (0<a.hits j) || (a.stage j).hit) = _
    rw [hit,tail_]
    unfold Job.stage
    rw [r]
    by_cases b:a.ts[j]=a.key
    · have q : decide ((a.hits j+1)%2=1) = !(decide (a.hits j%2=1)) := by
        cases k: decide (a.hits j%2=1)
        · have hk : ¬a.hits j%2=1 := of_decide_eq_false k
          simp [show (a.hits j+1)%2=1 by omega]
        · have hk : a.hits j%2=1 := of_decide_eq_true k
          simp [show ¬(a.hits j+1)%2=1 by omega]
      simp [b,q]
    · simp [b]
  · have le : a.ts.length≤j := Nat.le_of_not_gt h
    have le' : a.ts.length≤j+1 := Nat.le_succ_of_le le
    simp [Job.stage,Tick.advance,Job.hits,List.drop_eq_nil_iff.mpr le,
      List.drop_eq_nil_iff.mpr le',List.take_of_length_le le,List.take_of_length_le le']

private theorem nframe (a : Job) : a.records.length = a.ts.length*(2*a.n+1) := by
  let enc := @mask a.n
  have dim : ∀ t : Finset (Fin a.n), (enc t).length=a.n := by intro t; simp [enc,mask]
  unfold Job.records
  change (serial (a.ts.map enc)).length=_
  induction a.ts with
  | nil => simp [serial]
  | cons t ts ih =>
    change (pair (enc t) []++serial (ts.map enc)).length = _
    rw [List.length_append,show (pair (enc t) []).length=2*(enc t).length+1+0 from pair_length ..,dim,ih]
    simp [Nat.succ_mul,Nat.add_comm]

private theorem step_size (a : Job) (j : Nat) : (a.stage j).src.length≤(a.stage 0).src.length := by
  have h : (a.stage j).a.records.length≤(a.stage 0).a.records.length := by
    rw [nframe,nframe]
    apply Nat.mul_le_mul_right
    simp [Job.stage,List.length_drop]
  have len (u v : List Bool) : (pair u v).length=2*u.length+1+v.length := pair_length u v
  unfold Tick.src Job.src
  repeat rw [len]
  simp only [List.length_cons,List.length_nil,mask,List.length_ofFn]
  change 5+(2*a.n+1+(a.stage j).a.records.length)≤5+(2*a.n+1+(a.stage 0).a.records.length)
  omega

theorem computes_multiplicity : Computes Job.src Job.answer := by
  let N := fun a : Job=>a.ts.length+1
  let xs := fun (a : Job) j=>(a.stage j).src
  have transition : Computes (fun p : Σ a,Fin (N a)=>false::xs p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::xs p.1 (p.2.val+1)) := by
    apply (advance_bits.reindex (fun p : Σ a,Fin (N a)=>p.1.stage p.2.val)).congr
    intro ⟨a,j⟩
    change (a.stage j.val).a.ts.isEmpty::(a.stage j.val).advance.src = _
    rw [one]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq]
    change a.ts.drop j.val=[] ↔ j.val+1=N a
    rw [List.drop_eq_nil_iff]
    have lt := j.isLt
    dsimp [N] at *
    omega
  have startlen (a : Job) : a.ts.length≤(xs a 0).length := by
    have bound : a.ts.length≤a.records.length := by
      rw [nframe]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have len (u v : List Bool) : (pair u v).length=2*u.length+1+v.length := pair_length u v
    have e : (a.stage 0).a=a := by simp [Job.stage]
    change a.ts.length≤(pair _ (a.stage 0).a.src).length
    rw [e,Job.src,len,len]
    omega
  have all_ := computes_trajectory N xs (fun _=>Nat.zero_lt_succ _) (B:=1) (e:=1)
    (by intro a; simpa [N] using Nat.add_le_add_right (startlen a) 1)
    (by intro a j _; simpa using (step_size a j).trans (Nat.le_succ _)) transition
  have start : Prints Job.src (fun a=>xs a 0) :=
    ((constant Job.src [false,false]).both (copy Job.src)).congr (by intro a;rfl)
  have finish : Prints (fun a=>xs a (N a)) Job.answer := by
    apply (copy (fun a=>xs a (N a))).first.congr
    intro a
    simp [Job.stage,Job.answer,Job.hits,N,List.take_of_length_le (Nat.le_succ _)]
  exact (start.computes.then_ all_).then_ finish.computes

/-- The same candidate is compared to the entire physical row and to its
actual preceding physical records. No frequencies, parity or seen bits
are supplied. The emitted file is a single original frame or empty. -/
structure Site where
  n : Nat
  key : Finset (Fin n)
  earlier : List (Finset (Fin n))
  later : List (Finset (Fin n))

def Site.full (s : Site) : Job := ⟨s.n,s.key,s.earlier++s.key::s.later⟩
def Site.before (s : Site) : Job := ⟨s.n,s.key,s.earlier⟩
def Site.input (s : Site) := pair (mask s.key)
  (pair s.before.records (serial (s.later.map mask)))
def Site.keep (s : Site) : Bool :=
  decide (s.full.hits s.full.ts.length%2=1) && !decide (0<s.before.hits s.earlier.length)
def Site.output (s : Site) := if s.keep then serial [mask s.key] else []

theorem actual_candidate : Computes Site.input Site.output := by
  let raw := copy Site.input
  have before : Prints Site.input (fun s=>s.before.src) :=
    raw.first.both raw.second.first
  let stamped := raw.first.both (constant Site.input [])
  have full : Prints Site.input (fun s=>s.full.src) := by
    apply (raw.first.both (raw.second.first.append (stamped.append raw.second.second))).congr
    intro s
    unfold Site.full Job.src Job.records Site.before
    simp only [List.map_append,List.map_cons,serial,List.flatMap_append,List.flatMap_cons]
    rfl
  have all_ := full.computes.then_ (computes_multiplicity.reindex Site.full)
  have prev := before.computes.then_ (computes_multiplicity.reindex Site.before)
  let k := fun s : Site=>decide (s.full.hits s.full.ts.length%2=1)
  let u := fun s : Site=>decide (0<s.full.hits s.full.ts.length)
  let a := fun s : Site=>decide (s.before.hits s.earlier.length%2=1)
  let b := fun s : Site=>decide (0<s.before.hits s.earlier.length)
  have odd : Computes Site.input (fun s=>[k s]) := all_.then_ (takeBit k (fun s=>[u s])).computes
  have seen : Computes Site.input (fun s=>[b s]) := prev.then_ (dropOne a (fun s=>[b s])).computes
  let mid := fun s : Site=>pair [k s] (pair [b s] (pair (mask s.key) []))
  have part : Computes Site.input mid := odd.both (seen.both stamped.computes)
  let p := copy mid
  let accepted := choose p.second.first (constant mid []) p.second.second
  apply (part.then_ (choose p.first accepted (constant mid [])).computes).congr
  intro s
  cases g:k s <;> cases h:b s <;>
    simp [g,h,Site.output,Site.keep,←show k s=decide (s.full.hits s.full.ts.length%2=1) from rfl,
      ←show b s=decide (0<s.before.hits s.earlier.length) from rfl]
  simp only [serial,List.flatMap_singleton]
  rfl

#print axioms actual_candidate
#print axioms advance_bits
#print axioms computes_multiplicity
end SharpETH.Compact.NativeSupportScan






