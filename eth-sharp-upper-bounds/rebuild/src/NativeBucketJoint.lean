import NativeBucketEndpoint
import NativeBucketRank

namespace SharpETH.Compact.NativeBucket.Width.Endpoint
open Paper7 NativeDfsControl.Files ReductionLanguages
open NativeHighTerm (mask)
open NativeSupportNormalize (records records_cons)
open NativeDfsLeaf.MaskFile (choose)

structure Rows where
  n : Nat
  i : Nat
  masks : List (Finset (Fin n))
  bits : W
  acc : W

def Rows.src (s : Rows) := pair (tally s.i) (pair (records s.masks) (pair s.bits s.acc))
def Rows.head (s : Rows) := mask (s.masks.headD ∅)
def Rows.inner (s : Rows) : Cursor := ⟨s.i,0,s.head,s.bits,s.acc⟩
def Rows.next (s : Rows) : Rows :=
  if s.masks.isEmpty then s else
    let r := oneRow s.i 0 s.head s.bits
    ⟨s.n,s.i+1,s.masks.tail,r.1,s.acc++r.2⟩

private theorem masks_empty {n : Nat} (r : List (Finset (Fin n))) :
    (records r).length=0 ↔ r=[] := by
  cases r with
  | nil => simp [records,SharpUpper.Canonical.serial]
  | cons a aa =>
    rw [records_cons]
    have p : (pair (mask a) (records aa)).length=2*(mask a).length+1+(records aa).length := SharpUpper.Canonical.pair_length ..
    simp [p]

theorem rows_tick : Computes (fun s : Rows=>false::s.src)
    (fun s=>s.masks.isEmpty::s.next.src) := by
  let src := fun s : Rows=>false::s.src
  let p : Prints src Rows.src := dropOne (fun _=>false) Rows.src
  let m := p.second.first
  have flag : Prints src (fun s=>[s.masks.isEmpty]) := by
    apply (m.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    change (if (records s.masks).length=0 then [true] else [false])=[s.masks.isEmpty]
    simp only [masks_empty]
    cases s.masks <;> rfl
  let z := fun s : Rows=>if s.masks.isEmpty then [] else s.head
  have frames : Prints src (fun s=>pair (z s) (records s.masks.tail)) := by
    apply (m.ifEmpty (constant src (pair [] [])) m).congr
    intro s
    obtain ⟨n,i,ms,bits,acc⟩ := s
    cases ms with
    | nil => rfl
    | cons a as =>
      change (if (records (a::as)).length=0 then pair [] [] else records (a::as))=_
      rw [if_neg (fun e=>List.cons_ne_nil a as ((masks_empty _).mp e)),records_cons]
      rfl
  /- On the empty row list this padded inner invocation scans no bits,
     so the no-op branch remains an honest uniform execution. -/
  let call := fun s : Rows => Cursor.mk s.i 0 (z s) s.bits s.acc
  have caller : Prints src (fun s=>(call s).src) :=
    p.first.both ((constant src []).both (frames.first.both p.second.second.first |>.both p.second.second.second))
  have run := caller.computes.then_ (row.reindex call)
  have skip : Computes src (fun s=>tally (s.i+1)) := p.first.successor.computes
  have live := skip.both (frames.second.computes.both run)
  have out := SharpUpper.Canonical.Loop.Computes.selectEmpty m.computes p.computes live
  apply (flag.computes.append out).congr
  intro s
  change s.masks.isEmpty::(if (records s.masks).length=0 then s.src else
    pair (tally (s.i+1)) (pair (records s.masks.tail) (remaining (call s))))=_
  simp only [masks_empty]
  cases s with
  | mk n i ms b acc =>
    cases ms with
    | nil => rfl
    | cons a as => rfl

def allRows {n : Nat} (i : Nat) : List (Finset (Fin n)) → W → W × W
  | [], bits => (bits,[])
  | a::as,bits =>
      let r:=oneRow i 0 (mask a) bits
      let t:=allRows (i+1) as r.1
      (t.1, r.2++t.2)

def Rows.finish (s : Rows) :=
  let r := allRows s.i s.masks s.bits
  pair r.1 (s.acc++r.2)

theorem rows_progress (s : Rows) : s.next.finish=s.finish := by
  cases s with
  | mk n i ms b acc =>
    cases ms with
    | nil => rfl
    | cons a as => simp [Rows.next,Rows.finish,Rows.head,allRows,List.append_assoc]

def runRows (s : Rows) : Nat → Rows
  | 0 => s
  | j+1 => (runRows s j).next

theorem runRows_n (s : Rows) (j : Nat) : (runRows s j).n=s.n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (runRows s j).next.n=s.n
    unfold Rows.next
    split <;> exact ih

theorem runRows_length (s : Rows) (j : Nat) :
    (runRows s j).masks.length=s.masks.length-j := by
  induction j with
  | zero => simp [runRows]
  | succ j ih =>
    change (runRows s j).next.masks.length=_
    unfold Rows.next
    by_cases empty : (runRows s j).masks.isEmpty=true
    · rw [if_pos empty]
      have e := congrArg List.length (List.isEmpty_iff.mp empty)
      simp only [List.length_nil] at e
      omega
    · rw [if_neg empty]
      change (runRows s j).masks.tail.length=_
      rw [List.length_tail,ih]
      omega

theorem runRows_preserves (s : Rows) (j : Nat) : (runRows s j).finish=s.finish := by
  induction j with
  | zero => rfl
  | succ j ih => exact (rows_progress _).trans ih

private theorem psize (a b : W) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length ..

private theorem point_size (i j : Nat) :
    (pair (point i j) []).length=4*i+2*j+3 := by
  simp only [point,psize,tally,List.length_replicate,List.length_nil,Nat.add_zero]
  omega

theorem oneRow_bounds (i j : Nat) (ms bs : W) :
    (oneRow i j ms bs).1.length≤bs.length ∧
    (oneRow i j ms bs).2.length≤ms.length*(4*i+2*(j+ms.length)+3) := by
  induction ms generalizing j bs with
  | nil => simp [oneRow]
  | cons b ms ih =>
    let a : Cell := ⟨i,j,b,ms,bs⟩
    have rr := ih (j+1) a.rest
    have shrink : a.rest.length≤bs.length := by cases b <;> simp [a,Cell.rest]
    have more : a.encoded.length≤4*i+2*j+3 := by
      unfold Cell.encoded
      split
      · exact (point_size i j).le
      · simp
    change (oneRow i (j+1) ms a.rest).1.length≤bs.length ∧
      (a.encoded++(oneRow i (j+1) ms a.rest).2).length≤_
    refine ⟨rr.1.trans shrink,?_⟩
    rw [List.length_append,List.length_cons]
    calc
      _ ≤ (4*i+2*j+3)+ms.length*(4*i+2*(j+1+ms.length)+3) := Nat.add_le_add more rr.2
      _ ≤ _ := by nlinarith

theorem encoded_masks_len {n : Nat} (ms : List (Finset (Fin n))) :
    (records ms).length=ms.length*(2*n+1) := by
  induction ms with
  | nil => simp [records,SharpUpper.Canonical.serial]
  | cons a as ih =>
    rw [records_cons,psize,ih,List.length_cons]
    simp only [mask,List.length_ofFn]
    ring

theorem runRows_bounds (s : Rows) (j : Nat) :
    (runRows s j).i≤s.i+j ∧ (runRows s j).bits.length≤s.bits.length ∧
    (runRows s j).acc.length≤s.acc.length+j*s.n*(4*(s.i+j)+2*s.n+3) := by
  induction j with
  | zero => simp [runRows]
  | succ j ih =>
    change (runRows s j).next.i≤_ ∧ (runRows s j).next.bits.length≤_ ∧
      (runRows s j).next.acc.length≤_
    have same := runRows_n s j
    have L : ((runRows s j).head).length=s.n := by
      simp only [Rows.head,mask,List.length_ofFn,same]
    rcases ih with ⟨hI,hB,hA⟩
    have rr := oneRow_bounds (runRows s j).i 0 (runRows s j).head (runRows s j).bits
    rw [L,Nat.zero_add] at rr
    have mono : s.n*(4*(s.i+j)+2*s.n+3) ≤ s.n*(4*(s.i+(j+1))+2*s.n+3) :=
      Nat.mul_le_mul_left _ (by omega)
    have output : (oneRow (runRows s j).i 0 (runRows s j).head (runRows s j).bits).2.length ≤
        s.n*(4*(s.i+(j+1))+2*s.n+3) :=
      rr.2.trans (Nat.mul_le_mul_left _ (by omega))
    unfold Rows.next
    split
    · refine ⟨by omega,hB,hA.trans ?_⟩
      have t := Nat.mul_le_mul_left j mono
      have q := Nat.le_add_right (j*(s.n*(4*(s.i+(j+1))+2*s.n+3))) (s.n*(4*(s.i+(j+1))+2*s.n+3))
      simpa only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] using Nat.add_le_add_left (t.trans q) s.acc.length
    · dsimp only
      refine ⟨by omega,rr.1.trans hB,?_⟩
      rw [List.length_append]
      calc
        _ ≤ (s.acc.length+j*s.n*(4*(s.i+j)+2*s.n+3))+s.n*(4*(s.i+(j+1))+2*s.n+3) :=
          Nat.add_le_add hA output
        _ ≤ _ := by
          have t := Nat.mul_le_mul_left j mono
          rw [Nat.add_mul,Nat.one_mul,Nat.add_mul, Nat.mul_assoc j, Nat.mul_assoc j (s.n)]
          omega

private theorem runRows_empty (s : Rows) (h : s.masks=[]) (j : Nat) :
    runRows s j=s := by
  induction j with
  | zero => rfl
  | succ j ih => change (runRows s j).next=s;rw [ih];simp [Rows.next,h]

open SharpUpper.Canonical.Loop (computes_trajectory)

theorem rows_all : Computes Rows.src Rows.finish := by
  let N := fun s : Rows=>s.masks.length+1
  let tr := fun (s : Rows) j=>(runRows s j).src
  have tick : Computes (fun p : Σ s,Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (rows_tick.reindex (fun p : Σ s,Fin (N s)=>runRows p.1 p.2.val)).congr
    intro ⟨s,j⟩
    change (runRows s j.val).masks.isEmpty::(runRows s j.val).next.src=_
    rw [show (runRows s j.val).next=runRows s (j.val+1) from rfl]
    congr 1
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,←List.length_eq_zero_iff,runRows_length]
    have e:=j.isLt
    dsimp [N] at *
    omega
  have bits (s : Rows) :
      s.i+(records s.masks).length+s.bits.length+s.acc.length+1≤s.src.length+1 := by
    simp only [Rows.src,psize,tally,List.length_replicate]
    omega
  have input (s : Rows) : N s≤s.src.length+1 := by
    have e:=bits s
    have le : s.masks.length≤(records s.masks).length := by
      rw [encoded_masks_len]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left s.masks.length (by omega : 1≤2*s.n+1)
    dsimp [N];omega
  have bound (s : Rows) (j : Nat) (lim : j≤N s) :
      (tr s j).length≤30*(s.src.length+1)^3 := by
    let q := s.src.length+1
    have sq : 1≤q := by dsimp [q];omega
    have qq : q≤q^3 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right sq (by decide : 1≤3)
    by_cases empty : s.masks=[]
    · change (runRows s j).src.length≤_
      rw [runRows_empty s empty]
      exact (Nat.le_succ _).trans (qq.trans (Nat.le_mul_of_pos_left _ (by decide)))
    have jle := lim.trans (input s)
    have dims := bits s
    obtain ⟨hi,hb,ha⟩ := runRows_bounds s j
    have nle : s.n≤q := by
      have p : 1≤s.masks.length := by
        have ne : s.masks.length≠0 := fun e=>empty (List.length_eq_zero_iff.mp e)
        omega
      have rr := Nat.mul_le_mul_right (2*s.n+1) p
      rw [Nat.one_mul,←encoded_masks_len] at rr
      dsimp [q];omega
    have R : (records (runRows s j).masks).length≤(records s.masks).length := by
      rw [encoded_masks_len,encoded_masks_len,runRows_length,runRows_n]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have new : (runRows s j).acc.length≤q+q*q*(10*q+3) :=
      ha.trans (Nat.add_le_add (by dsimp [q];omega)
        (Nat.mul_le_mul (Nat.mul_le_mul jle nle) (by dsimp [q];omega)))
    change (runRows s j).src.length≤_
    rw [show (runRows s j).src.length=2*(runRows s j).i+1+
      (2*(records (runRows s j).masks).length+1+
        (2*(runRows s j).bits.length+1+(runRows s j).acc.length)) from by
      simp only [Rows.src,psize,tally,List.length_replicate]]
    change _≤30*q^3
    have q2 : q*q≤q^3 := by simpa only [pow_two] using Nat.pow_le_pow_right sq (by decide : 2≤3)
    have temp : (runRows s j).i≤2*q := by dsimp [q];omega
    have Rb : (records (runRows s j).masks).length+(runRows s j).bits.length≤q := by dsimp [q];omega
    nlinarith
  have run := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=30) (e:=3)
    (by
      intro s
      have e:=input s
      change N s≤30*(s.src.length+1)^3
      have q : 1≤s.src.length+1 := by omega
      have p : s.src.length+1≤(s.src.length+1)^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right q (by decide : 1≤3)
      exact e.trans (p.trans (Nat.le_mul_of_pos_left _ (by decide))))
    bound tick
  let p := copy (fun s : Rows=>(runRows s (N s)).src)
  apply (run.then_ p.second.second.computes).congr
  intro s
  have done : (runRows s (N s)).masks=[] := by
    rw [←List.length_eq_zero_iff,runRows_length]
    simp [N]
  rw [←runRows_preserves s (N s)]
  simp [Rows.finish,allRows,done]

#print axioms rows_all
#print axioms rows_tick
#print axioms rows_progress
#print axioms oneRow_bounds
#print axioms runRows_bounds
end SharpETH.Compact.NativeBucket.Width.Endpoint