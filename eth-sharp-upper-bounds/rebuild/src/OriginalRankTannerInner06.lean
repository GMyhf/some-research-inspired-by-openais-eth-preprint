import ClauseTannerBits
import ClauseTannerZip
import BinaryTrialSemantics
import BinaryLocalSearch
import ClauseTannerSmallWeight
import ClauseTannerWalshThreshold
import ClauseTannerPackedRow
import ClauseTannerDecode
import ClauseTannerLaunch
import ClauseTannerUniversal

namespace SharpETH.GeneralSender.TannerZip
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (computes_trajectory)

structure CutInput where
  count : Nat
  raw : Word
  room : count≤raw.length

def CutInput.source (s : CutInput) := pair (tally s.count) s.raw
def project : Bool→Bool→Bool := fun _ b=>b

def cutState (s : CutInput) (i : Nat) : Scan :=
  ⟨tally (s.count-i),s.raw.drop (min i s.count),s.raw.take (min i s.count)⟩

private theorem cut_step (s : CutInput) (i : Nat) :
    step project (cutState s i)=cutState s (i+1) := by
  by_cases hi : i<s.count
  · have le : i≤s.count := hi.le
    have lnext : i+1≤s.count := by omega
    have zero : ¬s.count-i=0 := by omega
    have nz : ¬ (s.raw.drop i).isEmpty = true := by
      intro he
      have el := List.isEmpty_iff.mp he
      have er := congrArg List.length el
      rw [List.length_drop,List.length_nil] at er
      exact (by have h := s.room; omega : False)
    have prefixEq : s.raw.take (i+1)=s.raw.take i ++ [(s.raw.drop i).headD false] := by
      rw [List.take_add]
      cases e : s.raw.drop i with
      | nil => exfalso; exact nz (by simp [e])
      | cons a as => rfl
    have tailT : (tally (s.count-i)).tail=tally (s.count-(i+1)) := by
      unfold tally
      rw [List.tail_replicate]
      congr 1
    have rightT : (s.raw.drop i).tail=s.raw.drop (i+1) := by
      rw [←List.drop_drop]
      simp
    have work : (tally (s.count-i)).isEmpty=false := by
      cases z:s.count-i with
      | zero => exact (zero z).elim
      | succ a => rfl
    simp only [cutState,min_eq_left le,min_eq_left lnext,step,work,
      Bool.false_eq_true,if_false,project,tailT,rightT,prefixEq]
  · have h : s.count ≤ i := Nat.le_of_not_gt hi
    have hs : s.count ≤ i+1 := by omega
    simp [step,cutState,tally,Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le hs,
      min_eq_right h,min_eq_right hs]

private theorem cut_file_length (s : Scan) :
    s.file.length=2*s.left.length+1+(2*s.right.length+1+s.acc.length) := by
  change (pair s.left (pair s.right s.acc)).length = _
  have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
    SharpUpper.Canonical.pair_length a b
  rw [plen,plen]

set_option maxHeartbeats 1600000 in
/-- Uniform cut of an actual word at a measured unary offset from its actual
head. Run precisely count+1 bounded ticks with no copying all slices. -/
theorem actual_cut (native_step : Computes Scan.src (fun s=>s.left.isEmpty::(step project s).file)) :
    Computes CutInput.source (fun s=>pair (s.raw.take s.count) (s.raw.drop s.count)) := by
  let N (s : CutInput) := s.count+1
  let tr (s : CutInput) (i : Nat) := (cutState s i).file
  have bootstrap : Prints CutInput.source (fun s=>tr s 0) := by
    apply ((copy CutInput.source).first.both ((copy CutInput.source).second.both (constant _ []))).congr
    intro s
    simp [tr,cutState,Scan.file]
  have span (s : CutInput) (i : Nat) : (tr s i).length≤4*((tr s 0).length+1)^1 := by
    simp only [tr,cut_file_length,cutState,tally,List.length_replicate,List.length_drop,List.length_take,
      Nat.sub_zero,min_eq_left (Nat.zero_le s.count),pow_one]
    omega
  have steps (s : CutInput) : N s≤4*((tr s 0).length+1)^1 := by
    simp only [N,tr,cut_file_length,cutState,tally,List.length_replicate,List.length_drop,List.length_take,
      Nat.sub_zero,min_eq_left (Nat.zero_le s.count),pow_one]
    omega
  have cb : Computes (fun p : Σ s : CutInput,Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (native_step.reindex (fun p : Σ s : CutInput,Fin (N s)=>cutState p.1 p.2.val)).congr
    intro p
    change (tally (p.1.count-p.2.val)).isEmpty::(step project (cutState p.1 p.2.val)).file=_
    rw [cut_step]
    have b := p.2.isLt
    have prop : p.1.count-p.2.val=0 ↔ p.2.val+1=N p.1 := by dsimp [N] at b ⊢; omega
    have blank : (tally (p.1.count-p.2.val)).isEmpty=decide (p.1.count-p.2.val=0) := by
      cases p.1.count-p.2.val <;> rfl
    rw [blank,decide_eq_decide.mpr prop]
  have run := @computes_trajectory CutInput N tr (fun s=>Nat.succ_pos _) 4 1 steps
    (fun s i _=> span s i) cb
  have out : Prints (fun s=>tr s (N s))
      (fun s=>pair (s.raw.take s.count) (s.raw.drop s.count)) := by
    apply ((copy (fun s=>tr s (N s))).second.second.both
      (copy (fun s=>tr s (N s))).second.first).congr
    intro s
    simp [cutState,N]
  exact bootstrap.computes.then_ (run.then_ out.computes)

theorem actual_cut_from_counters :
    Computes CutInput.source (fun s=>pair (s.raw.take s.count) (s.raw.drop s.count)) :=
  actual_cut (tick project)

#print axioms actual_cut_from_counters
#print axioms cut_file_length
#print axioms actual_cut
end SharpETH.GeneralSender.TannerZip




namespace SharpETH.GeneralSender.TannerZip.Chunks
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (Computes.selectEmpty)
open SharpUpper.Canonical (serial)

structure Build where
  width : Nat
  remaining : Nat
  pending : Word
  acc : Word
  room : remaining*width≤pending.length

def Build.file (s : Build) :=
  pair (tally s.width) (pair (tally s.remaining) (pair s.pending s.acc))
def Build.src (s : Build) := false::s.file

def Build.cutWidth (s : Build) := if s.remaining=0 then 0 else s.width

def Build.cut (s : Build) : CutInput :=
  ⟨s.cutWidth,s.pending,by
    by_cases e:s.remaining=0
    · simp [Build.cutWidth,e]
    · simp only [Build.cutWidth,if_neg e]
      exact (by
        have mul := Nat.mul_le_mul_right s.width (Nat.pos_of_ne_zero e)
        simpa using mul : s.width≤s.remaining*s.width).trans s.room⟩

def advance (s : Build) : Build :=
  if e:s.remaining=0 then s else
    ⟨s.width,s.remaining-1,s.pending.drop s.width,
      s.acc++pair (s.pending.take s.width) [],by
        have eq : (s.remaining-1)*s.width+s.width=s.remaining*s.width := by
          conv_rhs => rw [←show s.remaining-1+1=s.remaining by omega]
          rw [Nat.add_mul,Nat.one_mul]
        have room := s.room
        rw [List.length_drop]
        omega⟩

/-- One actual row-frame extraction tick. The split offset and stopping
counter are read from this run, with no chosen row supplied separately. -/
theorem actual_chunk_tick :
    Computes Build.src (fun s=>decide (s.remaining=0)::(advance s).file) := by
  let snapshot : Prints Build.src Build.file := dropOne (fun _=>false) Build.file
  have n := snapshot.second.first
  have old := snapshot.second.second.second
  have width : Prints Build.src (fun s=>tally s.cutWidth) := by
    apply (n.ifEmpty (constant _ []) snapshot.first).congr
    intro s
    by_cases e:s.remaining=0 <;> simp [e,tally,Build.cutWidth]
  have rect : Prints Build.src (fun s=>(s.cut).source) :=
    width.both snapshot.second.second.first
  have split := rect.computes.then_ (actual_cut_from_counters.reindex Build.cut)
  have pre : Computes (fun s => pair (s.cut.raw.take s.cut.count) (s.cut.raw.drop s.cut.count))
      (fun s : Build=> s.cut.raw.take s.cut.count) :=
    (fst_ (fun s : Build=>s.cut.raw.take s.cut.count)
      (fun s=>s.cut.raw.drop s.cut.count)).computes
  have post : Computes (fun s => pair (s.cut.raw.take s.cut.count) (s.cut.raw.drop s.cut.count))
      (fun s : Build=> s.cut.raw.drop s.cut.count) :=
    (snd_ (fun s : Build=>s.cut.raw.take s.cut.count)
      (fun s=>s.cut.raw.drop s.cut.count)).computes
  have decf : Prints Build.src (fun s=>tally (s.remaining-1)) := by
    have plus : Prints Build.src (fun s=>tally ((s.remaining-1)+1)) := by
      apply (n.ifEmpty (constant _ [true]) n).congr
      intro s
      cases s.remaining <;> simp [tally]
    exact plus.then_ (predecessor (fun s : Build=>s.remaining-1))
  have framed := (split.then_ pre).both (constant Build.src []).computes
  have todo := snapshot.first.computes.both
    (decf.computes.both ((split.then_ post).both (old.computes.append framed)))
  have task : Computes Build.src (fun s=>(advance s).file) := by
    apply (Computes.selectEmpty n.computes snapshot.computes todo).congr
    intro s
    by_cases e:s.remaining=0 <;> simp [e,tally,advance,Build.cut,Build.cutWidth,Build.file]
  have sign : Prints Build.src (fun s=>[decide (s.remaining=0)]) := by
    apply (n.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro s
    cases s.remaining <;> simp [tally]
  exact sign.computes.append task

#print axioms actual_chunk_tick
end SharpETH.GeneralSender.TannerZip.Chunks


namespace SharpETH.GeneralSender.TannerZip.Chunks
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (computes_trajectory)

structure Input where
  width : Nat
  count : Nat
  raw : Word
  room : count*width ≤ raw.length

def Input.head (s : Input) : Word :=
  pair (tally s.width) (pair (tally s.count) s.raw)

def Input.frameRow (s : Input) (j : Nat) : Word :=
  pair ((s.raw.drop (j*s.width)).take s.width) []

def Input.out (s : Input) : Word :=
  (List.range s.count).flatMap s.frameRow

def Input.state (s : Input) (j : Nat) : Build :=
  ⟨s.width,s.count-j,s.raw.drop (min j s.count*s.width),
    (List.range (min j s.count)).flatMap s.frameRow,by
      have h : min j s.count+(s.count-j)=s.count := by omega
      have z : (min j s.count+(s.count-j))*s.width=s.count*s.width :=
        congrArg (fun t : Nat=>t*s.width) h
      rw [Nat.add_mul] at z
      have room := s.room
      rw [List.length_drop]
      omega⟩

theorem at_next (s : Input) (j : Nat) : advance (s.state j)=s.state (j+1) := by
  unfold Input.state advance
  by_cases h:j<s.count
  · have hk : j+1≤s.count := by omega
    rw [dif_neg (by omega : ¬s.count-j=0)]
    simp only [min_eq_left (Nat.le_of_lt h),min_eq_left hk,
      List.range_succ,List.flatMap_append,List.flatMap_singleton,Input.frameRow,
      Nat.add_mul,Nat.one_mul,List.drop_drop]
    congr 1
  · have hl : s.count≤j := Nat.le_of_not_gt h
    rw [dif_pos (by omega : s.count-j=0)]
    simp [min_eq_right hl,min_eq_right (by omega : s.count≤j+1),Nat.sub_eq_zero_of_le hl,
      Nat.sub_eq_zero_of_le (by omega : s.count≤j+1)]

private theorem local_pair_length (x y : Word) :
    (pair x y).length=2*x.length+1+y.length :=
  SharpUpper.Canonical.pair_length x y

private theorem frame_bound (s : Input) (ls : List Nat) :
    (ls.flatMap s.frameRow).length ≤ ls.length*(2*s.width+1) := by
  induction ls with
  | nil => simp
  | cons j ls ih =>
    have one : (s.frameRow j).length≤2*s.width+1 := by
      change (pair ((s.raw.drop (j*s.width)).take s.width) []).length ≤ _
      rw [local_pair_length,List.length_take,List.length_nil]
      have h := min_le_left s.width (s.raw.drop (j*s.width)).length
      omega
    simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] using
      ((Nat.add_le_add one ih).trans (by omega :
        2*s.width+1+ls.length*(2*s.width+1) ≤ ls.length*(2*s.width+1)+(2*s.width+1)))

private theorem build_length (a : Build) :
    a.file.length = 2*a.width+1+(2*a.remaining+1+(2*a.pending.length+1+a.acc.length)) := by
  change (pair (tally a.width) (pair (tally a.remaining) (pair a.pending a.acc))).length=_
  rw [local_pair_length,local_pair_length,local_pair_length]
  simp [tally]

private theorem state_zero_length (s : Input) :
    (s.state 0).file.length=2*s.width+1+(2*s.count+1+(2*s.raw.length+1)) := by
  rw [build_length]
  simp [Input.state]

private theorem state_length (s : Input) (j : Nat) :
    (s.state j).file.length ≤ 4*((s.state 0).file.length+1)^1 := by
  have bound_ := frame_bound s (List.range (min j s.count))
  rw [List.length_range] at bound_
  have prod : min j s.count*(2*s.width+1) ≤ s.count*(2*s.width+1) :=
    Nat.mul_le_mul_right _ (min_le_right ..)
  have dr : (s.raw.drop (min j s.count*s.width)).length≤s.raw.length := by
    rw [List.length_drop]; exact Nat.sub_le _ _
  have cap := s.room
  rw [build_length,state_zero_length]
  change 2*s.width+1+(2*(s.count-j)+1+(2*(s.raw.drop (min j s.count*s.width)).length+1+
    ((List.range (min j s.count)).flatMap s.frameRow).length)) ≤ _
  have linmul : s.count*(2*s.width+1)≤2*s.raw.length+s.count := calc
    s.count*(2*s.width+1) = 2*(s.count*s.width)+s.count := by ring
    _ ≤ 2*s.raw.length+s.count := by omega
  have linear := bound_.trans (prod.trans linmul)
  have rem := Nat.sub_le s.count j
  rw [pow_one]
  omega

/-- A fixed physical full sequential chunker. Each row is framed by the same
unary-length encoding as the retained-word loop, including width zero. -/
theorem actual_all_chunks : Computes Input.head Input.out := by
  let tr (s : Input) (j : Nat) := (s.state j).file
  let N (s : Input) := s.count+1
  have initial : Prints Input.head (fun s=>tr s 0) := by
    let x := copy Input.head
    apply (x.first.both (x.second.first.both (x.second.second.both (constant _ [])))).congr
    intro s
    simp [tr,Input.state,Build.file]
  have ticks (s : Input) : N s≤4*((tr s 0).length+1)^1 := by
    dsimp [N,tr]
    rw [state_zero_length,pow_one]
    omega
  have cb : Computes (fun p : Σ s : Input,Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply (actual_chunk_tick.reindex (fun p : Σ s : Input,Fin (N s)=>p.1.state p.2.val)).congr
    intro p
    change decide (p.1.count-p.2.val=0)::(advance (p.1.state p.2.val)).file = _
    rw [at_next]
    have bound := p.2.isLt
    have ok : p.1.count-p.2.val=0 ↔ p.2.val+1=N p.1 := by dsimp [N] at bound ⊢; omega
    rw [decide_eq_decide.mpr ok]
  have run := @computes_trajectory Input N tr (fun _=>Nat.succ_pos _) 4 1 ticks
    (fun s j _=>state_length s j) cb
  have tail : Prints (fun s=>tr s (N s)) Input.out := by
    apply ((copy (fun s=>tr s (N s))).second.second.second).congr
    intro s
    simp [Input.out,Input.state,N]
  exact initial.computes.then_ (run.then_ tail.computes)

#print axioms at_next
#print axioms actual_all_chunks
end SharpETH.GeneralSender.TannerZip.Chunks










namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender
open ETHSharpOuter.Greedy
open ETHSharpOuter.BinaryLocal (passes)
open scoped BigOperators

theorem ones_sum (x : Word) : ones x=(x.map Bool.toNat).sum := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [ones,Nat.add_comm] at ih ⊢ <;> simp [ih]

theorem zip_fn {w : Nat} (f : Bool→Bool→Bool) (u v : Fin w → Bool) :
    List.zipWith f (List.ofFn u) (List.ofFn v)=List.ofFn (fun i=>f (u i) (v i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_zipWith,List.getElem_ofFn]

structure DotRead where
  width : Nat
  vec : Fin width → Bool
  row : Fin width → Bool

def DotRead.word (s : DotRead) : Word := pair (List.ofFn s.vec) (List.ofFn s.row)

def packedDots (s : DotRead) : Word := List.ofFn (fun i=>s.row i && s.vec i)

theorem dot_even_pass (s : DotRead) :
    ones (packedDots s)%2=0 ↔ passes s.vec s.row := by
  unfold passes rowPass
  rw [count_as_sum,Nat.even_iff,ones_sum]
  simp only [packedDots,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  have t (b : Bool) : b.toNat = if b=true then 1 else 0 := by cases b <;> rfl
  simp only [t]

theorem actual_dot_accept :
    Computes DotRead.word (fun s=>[decide (passes s.vec s.row)]) := by
  let q (s : DotRead) : TannerZip.Zipped := ⟨(List.ofFn s.vec,List.ofFn s.row),by simp⟩
  have xy : Computes DotRead.word packedDots := by
    apply ((TannerZip.actual_zip fun b c=>c&&b).reindex q).congr
    intro s
    exact zip_fn _ _ _
  have parity := xy.then_ (actual_word_parity.reindex packedDots).computes
  have b := parity.then_ (substitute (fun s : DotRead=>[decide (ones (packedDots s)%2=1)])
    (fun x=>[!x])).computes
  apply b.congr
  intro s
  apply congrArg List.singleton
  have h := Nat.mod_lt (ones (packedDots s)) (by decide : 0<2)
  have bit : decide (passes s.vec s.row)=decide (ones (packedDots s)%2=0) :=
    decide_eq_decide.mpr (dot_even_pass s).symm
  rw [bit]
  by_cases z : ones (packedDots s)%2=0
  · simp [z]
  · have j : ones (packedDots s)%2=1 := by omega
    simp [j]

#print axioms dot_even_pass
#print axioms actual_dot_accept
end SharpETH.GeneralSender.TannerBits


namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender.ClauseBank (serialInput actual_retained_map)
open ETHSharpOuter.BinaryLocal (passes)

structure WordTest where
  width : Nat
  word : Fin width → Bool

def WordTest.raw (a : WordTest) : Word := List.ofFn a.word
abbrev Row (a : WordTest) := Fin a.width → Bool
def wordRow (a : WordTest) (v : Row a) : Word := List.ofFn v
def zeroRow (a : WordTest) : Row a := fun _=>false

def rowFlag (a : WordTest) (v : Row a) : Word := [decide (passes a.word v)]

theorem raw_zero_row : Prints WordTest.raw (fun a=>wordRow a (zeroRow a)) := by
  apply (substitute WordTest.raw (fun _=>[false])).congr
  intro a
  rw [←List.map_eq_flatMap,List.map_const',WordTest.raw,List.length_ofFn]
  apply List.ext_getElem
  · simp [wordRow]
  · intro i h₁ h₂
    simp only [wordRow,List.getElem_replicate,List.getElem_ofFn,zeroRow]

set_option maxHeartbeats 1500000 in
theorem actual_row_flag :
    Computes (fun p : Σ a : WordTest, Row a=>pair p.1.raw (wordRow p.1 p.2))
      (fun p=>rowFlag p.1 p.2) := by
  let q (p : Σ a : WordTest, Row a) : DotRead := ⟨p.1.width,p.1.word,p.2⟩
  exact actual_dot_accept.reindex q

/-- Evaluate physically framed raw matrix rows against one actual word,
reusing that word without storing a menu of possible vectors. -/
theorem actual_test_all_rows :
    Computes (fun p : Σ a : WordTest,List (Row a)=>pair p.1.raw (serialInput (wordRow p.1) p.2))
      (fun p=>p.2.flatMap (rowFlag p.1)) :=
  actual_retained_map WordTest.raw wordRow rowFlag zeroRow raw_zero_row actual_row_flag

#print axioms actual_row_flag
#print axioms actual_test_all_rows
end SharpETH.GeneralSender.TannerBits


namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (Computes.selectEmpty)
open SharpETH.GeneralSender.ClauseBank (serialInput)
open ETHSharpOuter.BinaryLocal (passes)

structure LocalPoint where
  cut : Nat
  x : WordTest
  rows : List (Row x)

def LocalPoint.raw (a : LocalPoint) :=
  pair (tally a.cut) (pair a.x.raw (serialInput (wordRow a.x) a.rows))

def noFalse : Word→Word := List.flatMap (fun x=>if x then [] else [true])

theorem noFalse_zero (xs : Word) :
    (noFalse xs).length=0 ↔ xs.all id=true := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x
    · simp [noFalse]
    · simpa [noFalse] using ih

theorem flags_true {a : WordTest} (rows : List (Row a)) :
    (rows.flatMap (rowFlag a)).all id=true ↔ ∀ v∈rows, passes a.word v := by
  induction rows with
  | nil => simp
  | cons v rs ih =>
    simp only [List.flatMap_cons,rowFlag,List.singleton_append,List.all_cons,Bool.and_eq_true,
      id_eq,decide_eq_true_eq,List.mem_cons,forall_eq_or_imp]
    exact and_congr_right (fun _=>ih)

/-- One actual incoming kernel word is tested against every retained
matrix row. Match the original exact, open upper cutoff. -/
theorem actual_local_point :
    Computes LocalPoint.raw (fun s=>[decide (0<ones s.x.raw ∧ ones s.x.raw<s.cut ∧
      ∀ r∈s.rows,passes s.x.word r)]) := by
  let src := LocalPoint.raw
  have raw := copy src
  let k (s : LocalPoint) : LimitWord := (s.cut,s.x.raw)
  have weight := (raw.first.both raw.second.first).then_ (actual_small_nonzero.reindex k)
  have test := (weight.then_ (substitute (fun s : LocalPoint=>[decide (0<ones s.x.raw ∧
    ones s.x.raw<s.cut)]) (fun x=>if x then [true] else []))).computes
  have rows := raw.second.computes.then_ (actual_test_all_rows.reindex
    (fun s : LocalPoint=> (⟨s.x,s.rows⟩ : Σ a : WordTest,List (Row a))))
  have bools := rows.then_ ((substitute (fun b : Word=>b) (fun x=>if x then [] else [true])).reindex
    (fun s : LocalPoint=>s.rows.flatMap (rowFlag s.x))).computes
  have all := Computes.selectEmpty bools (constant src [true]).computes (constant src [false]).computes
  apply (Computes.selectEmpty test (constant src [false]).computes all).congr
  intro s
  by_cases small : 0<ones s.x.raw ∧ ones s.x.raw<s.cut
  · have ok := (noFalse_zero (s.rows.flatMap (rowFlag s.x))).trans (flags_true s.rows)
    change (if (List.flatMap (fun x=>if x then [true] else [])
      [decide (0<ones s.x.raw ∧ ones s.x.raw<s.cut)]).length=0 then [false] else
      if (noFalse (s.rows.flatMap (rowFlag s.x))).length=0 then [true] else [false]) = _
    by_cases every : ∀ r∈s.rows,passes s.x.word r
    · simp [small.1,small.2,ok]
      simp only [if_pos every,decide_eq_true every]
    · simp [small.1,small.2,ok]
      simp only [if_neg every,decide_eq_false every]
  · have falseAll : ¬(0<ones s.x.raw ∧ ones s.x.raw<s.cut ∧
      ∀ r∈s.rows,passes s.x.word r) := fun h=>small ⟨h.1,h.2.1⟩
    simp [small,falseAll]

#print axioms flags_true
#print axioms actual_local_point
end SharpETH.GeneralSender.TannerBits



namespace SharpETH.GeneralSender.TannerBits
open Paper7 NativeDfsControl Files
open SharpETH.GeneralSender.ClauseBank (serialInput)
open SharpUpper.Canonical.Loop (Computes.selectEmpty)

structure GraphPoint where
  q : Nat
  character : WordTest
  shifts : List (Row character)

def GraphPoint.raw (s : GraphPoint) :=
  pair (tally s.q) (pair s.character.raw (serialInput (wordRow s.character) s.shifts))

def oddPorts (s : GraphPoint) : Word :=
  (s.shifts.flatMap (rowFlag s.character)).map (!·)

def passGraphPoint (s : GraphPoint) : Prop :=
  ones s.character.raw=0 ∨ s.q*walshGap (s.q,oddPorts s)≤(oddPorts s).length

instance (s : GraphPoint) : Decidable (passGraphPoint s) := by
  unfold passGraphPoint
  infer_instance

/-- Real per-point Walsh test from an actual character word and actual
retained shift rows. The original zero-character exception is explicit. -/
theorem actual_graph_point :
    Computes GraphPoint.raw (fun s=>[decide (passGraphPoint s)]) := by
  let raw := copy GraphPoint.raw
  have isZ := raw.second.first.then_ (tally_ones.reindex (fun s : GraphPoint=>s.character.raw))
  have sign := raw.second.computes.then_ (actual_test_all_rows.reindex
    (fun s : GraphPoint=>(⟨s.character,s.shifts⟩ : Σ a : WordTest,List (Row a))))
  have odd : Computes GraphPoint.raw oddPorts := by
    apply (sign.then_ (substitute (fun s : GraphPoint=>s.shifts.flatMap (rowFlag s.character))
      (fun b=>[!b])).computes).congr
    intro s
    rw [←List.map_eq_flatMap]
    rfl
  have query : Computes GraphPoint.raw (fun s=>walshInput (s.q,oddPorts s)) :=
    raw.first.computes.both odd
  have score := query.then_ ((actual_walsh_threshold.reindex
    (fun s : GraphPoint=>(s.q,oddPorts s))).computes)
  apply (Computes.selectEmpty isZ.computes (constant GraphPoint.raw [true]).computes score).congr
  intro s
  change (if (tally (ones s.character.raw)).length=0 then [true]
    else [decide (s.q*walshGap (s.q,oddPorts s)≤(oddPorts s).length)]) = _
  by_cases h : ones s.character.raw=0 <;> simp [h,tally,passGraphPoint]

#print axioms actual_graph_point
end SharpETH.GeneralSender.TannerBits


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files FinitePrecision NativeBinary
open NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.BinaryLocal
open SharpETH.GeneralSender.TannerBits

def physicalWord (a : FinishedRank) : WordTest :=
  ⟨a.width, wordAt a.width a.chosen⟩

theorem physical_word_bytes (a : FinishedRank) : (physicalWord a).raw = a.out := by
  unfold physicalWord WordTest.raw FinishedRank.out mask
  rw [low_digits]
  apply congrArg List.ofFn
  funext i
  exact wordAt_rank_bit _ _ a.chosen_fit i

structure RetainedTest where
  a : FinishedRank
  threshold : Nat
  bank : List (Row (physicalWord a))
  bound : Word

def RetainedTest.ctx (s : RetainedTest) : Word :=
  pair (tally s.threshold) (serialInput (wordRow (physicalWord s.a)) s.bank)

def RetainedTest.request (s : RetainedTest) : Word :=
  pair s.a.src (pair s.bound s.ctx)

def RetainedTest.prepared (s : RetainedTest) : Word :=
  pair (tally s.threshold)
    (pair (physicalWord s.a).raw (serialInput (wordRow (physicalWord s.a)) s.bank))

/-- An actual weakly guarded rank request becomes the input of the exact
parity verifier. Width and witness are semantic indices only: each body
and candidate byte is read from the request, and its guard is removed. -/
theorem actual_prepare_inner_point :
    Computes RetainedTest.request RetainedTest.prepared := by
  let x := copy RetainedTest.request
  have input : Computes RetainedTest.request (fun s=>(physicalWord s.a).raw) := by
    apply (x.first.computes.then_ (actual_selected_payload.reindex RetainedTest.a)).congr
    intro s
    exact (physical_word_bytes s.a).symm
  exact x.second.second.first.computes.both (input.both x.second.second.second.computes)

theorem actual_inner_graph_point :
    Computes RetainedTest.request (fun s=>[decide
      (passGraphPoint ⟨s.threshold,physicalWord s.a,s.bank⟩)]) :=
  actual_prepare_inner_point.then_ (actual_graph_point.reindex
    (fun s : RetainedTest=>⟨s.threshold,physicalWord s.a,s.bank⟩))

theorem actual_inner_local_point :
    Computes RetainedTest.request (fun s=>[decide (0<ones (physicalWord s.a).raw ∧
      ones (physicalWord s.a).raw<s.threshold ∧
      ∀ r∈s.bank,passes (physicalWord s.a).word r)]) :=
  actual_prepare_inner_point.then_ (actual_local_point.reindex
    (fun s : RetainedTest=>⟨s.threshold,physicalWord s.a,s.bank⟩))

#print axioms physical_word_bytes
#print axioms actual_prepare_inner_point
#print axioms actual_inner_graph_point
#print axioms actual_inner_local_point
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy
open SharpETH.GeneralSender.TannerZip.Chunks (actual_all_chunks)

structure InnerSeed where
  threshold : Nat
  matrix : SharpETH.GeneralSender.TannerZip.Chunks.Input

def InnerSeed.source (s : InnerSeed) : Word :=
  pair (tally s.threshold) s.matrix.head

def InnerSeed.context (s : InnerSeed) : Word :=
  pair (tally s.threshold) s.matrix.out

def InnerSeed.seed (s : InnerSeed) : Bank :=
  rankSeed (s.matrix.width,s.context)

/-- Convert measured threshold, row width and count, and actual packed
matrix into the complete inner checker launch. Its exponential rank cap
is a binary guard, and the row bank comes from the original input word. -/
theorem actual_inner_seed :
    Computes InnerSeed.source (fun s=>s.seed.encode) := by
  let p := copy InnerSeed.source
  have rows : Computes InnerSeed.source (fun s=>s.matrix.out) :=
    p.second.computes.then_ (actual_all_chunks.reindex InnerSeed.matrix)
  have body : Computes InnerSeed.source InnerSeed.context := p.first.computes.both rows
  have ready : Computes InnerSeed.source
      (fun s=>tannerInput (s.matrix.width,s.context)) := p.second.first.computes.both body
  exact ready.then_ ((actual_rank_seed.reindex (fun s : InnerSeed=>(s.matrix.width,s.context))).computes)

/-- The exact two-bit score emitted by a genuine inner checker is derived
from the raw bit it returns, not from a supplied Prop verdict. -/
theorem actual_score_bit (decode : Bool → Nat) (w : Nat) :
    Prints (fun b : Bool=>[b]) (fun b=>mask w (decode b)) := by
  apply (substitute (fun b : Bool=>[b]) (fun b=>mask w (decode b))).congr
  intro b
  simp

#print axioms actual_inner_seed
#print axioms actual_score_bit
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy

structure PackedInner where
  seed : InnerSeed
  rejects : Nat → Bool

def PackedInner.state (p : PackedInner) : AllEnd :=
  ⟨p.seed.matrix.width+1,2^p.seed.matrix.width,p.seed.context,p.rejects,Nat.two_pow_pos _⟩

/-- Actual packed matrix and measured dimensions to proof-owned exhaustive
point testing, counted on one machine. The physical point callback is
separate and must supply its own literal returned file and costs. -/
theorem actual_packed_inner (P : Decider) (pSlot : Fin P.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a C e K h L b : Nat,
      ∀ (s : PackedInner) (T W : Nat→Nat),
      let state := s.state
      let states := fun j=>(render state.rw 2 state.limit state.body (acceptScore state.bad) 2 j).encode
      (∀ j<state.limit,FileCall.Returns P pSlot
        (Fields.word (render state.rw 2 state.limit state.body (acceptScore state.bad) 2 j).request)
        (Fields.word (mask 2 (acceptScore state.bad j))) (T j) (W j)) →
      let start := A*((s.seed.source).length+1)^a
      let pre := fun j=>C*((false::states j).length+2+1)^e
      let fixed := K*((states 0).length+(states state.limit).length+1)^h
      let post := L*((states state.limit).length+1)^b
      ∃ u ≤ start+1+(fixed+spent states (fun j=>pre j+T j) state.limit+1+post),
        FileCall.Returns Z z (Fields.word s.seed.source) (Fields.word [state.goodBit]) u
          (max start (max (max fixed (spaceAt states (fun j=>pre j+W j) state.limit)) post)) := by
  obtain ⟨B,bSlot,A,a,begin⟩ := actual_inner_seed
  obtain ⟨D,dSlot,C,e,K,h,L,b,run⟩ := actual_universal_rank P pSlot
  refine ⟨call B bSlot D,slot bSlot dSlot,A,a,C,e,K,h,L,b,?_⟩
  intro s T W state states every
  have cap : state.limit < 2^state.rw := by
    change 2^s.seed.matrix.width < 2^(s.seed.matrix.width+1)
    rw [pow_succ]
    have q := Nat.two_pow_pos s.seed.matrix.width
    omega
  obtain ⟨x,hx,first⟩ := begin s.seed
  have firstEq : s.seed.seed.encode=states 0 :=
    rank_seed_identity _ _ _
  change FileCall.Returns B bSlot (Fields.word s.seed.source) (Fields.word s.seed.seed.encode)
    x (A*((s.seed.source).length+1)^a) at first
  rw [firstEq] at first
  obtain ⟨y,hy,last_⟩ := run state T W cap every
  obtain ⟨u,hu,done⟩ := FileCall.executed B bSlot D dSlot _ _ _ x y _ _ first last_
  have bare : u ≤ (x+1)+y := by omega
  exact ⟨u,bare.trans (Nat.add_le_add (Nat.add_le_add_right hx 1) hy),done⟩

#print axioms actual_packed_inner
end SharpETH.GeneralSender.ClauseBank

