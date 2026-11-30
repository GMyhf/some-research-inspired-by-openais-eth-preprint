import OriginalRankTannerBoth02
import ClauseReverse
import Paper7.NativePublicBinaryFiles
import ClauseTannerBasisCell
import CanonicalLoop
import CanonicalRagged
import ClauseTannerBasisMaskSem
import RetainedFrameGrowth

namespace SharpETH.GeneralSender.TannerZip
open Paper7 NativeDfsControl Files

structure WordSlice where
  offset : Nat
  span : Nat
  raw : Word
  room : offset+span≤raw.length

def WordSlice.src (s : WordSlice) := pair (tally s.offset) (pair (tally s.span) s.raw)
def WordSlice.out (s : WordSlice) := (s.raw.drop s.offset).take s.span

/-- A physical measured two-counter subword extraction, used by both the
Walsh shift-row reader and the local coefficient-bit reader. -/
theorem actual_slice :
    Computes WordSlice.src WordSlice.out := by
  let r := copy WordSlice.src
  let a (s : WordSlice) : CutInput := ⟨s.offset,s.raw,by have h:=s.room; omega⟩
  have prep : Prints WordSlice.src (fun s=>(a s).source) := r.first.both r.second.second
  have x := prep.computes.then_ (actual_cut_from_counters.reindex a)
  have tail : Prints (fun s : WordSlice=>pair (s.raw.take s.offset) (s.raw.drop s.offset))
      (fun s=>s.raw.drop s.offset) := (copy _).second
  let b (s : WordSlice) : CutInput := ⟨s.span,s.raw.drop s.offset,by
    rw [List.length_drop]; have h:=s.room; omega⟩
  have ready : Computes WordSlice.src (fun s=>(b s).source) :=
    r.second.first.computes.both (x.then_ tail.computes)
  have cut := ready.then_ (actual_cut_from_counters.reindex b)
  have read : Prints (fun s : WordSlice=>pair s.out ((s.raw.drop s.offset).drop s.span)) WordSlice.out :=
    (copy _).first
  exact cut.then_ read.computes

#print axioms actual_slice
end SharpETH.GeneralSender.TannerZip

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open NativeDfsLeaf.MaskFile (mask)

structure UnaryVertex where
  width : Nat
  value : Nat
  fit : value<2^width

def UnaryVertex.raw (s : UnaryVertex) := pair (tally s.width) (tally s.value)

theorem unary_vertex_field (s : UnaryVertex) :
    Paper7.CircuitEncoding.Code.field s.width s.value = (mask s.width s.value).reverse := by
  unfold Paper7.CircuitEncoding.Code.field mask
  rw [low_digits,Paper7.NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn
  funext j
  have e : j.rev.val=s.width-1-j.val := by
    change s.width-(j.val+1)=_
    omega
  rw [e]
  exact Paper7.UniversalGenerator.digits_bit _ _ s.fit j

/-- Reuse frozen physical binary encoder and verified byte reversal. The
unary input consists of the actual shortened graph vertex number, not a
rank exponential in the number of matrix cells. -/
theorem actual_unary_vertex :
    Computes UnaryVertex.raw (fun s=>mask s.width s.value) := by
  let x := copy UnaryVertex.raw
  have msb := Paper7.NativePublicNumbers.binary_from UnaryVertex.raw UnaryVertex.width
    UnaryVertex.value UnaryVertex.fit x.first x.second
  have lsb := msb.computes.then_ (actual_reverse.reindex
    (fun s : UnaryVertex=>Paper7.CircuitEncoding.Code.field s.width s.value))
  apply lsb.congr
  intro s
  change (CircuitEncoding.Code.field s.width s.value).reverse = mask s.width s.value
  rw [unary_vertex_field,List.reverse_reverse]

#print axioms unary_vertex_field
#print axioms actual_unary_vertex
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)
open SharpETH.GeneralSender.TannerZip (WordSlice actual_slice)
open SharpETH.GeneralSender.TannerBits (BasisRightCell actual_right_cell)

structure PhysicalBasisRead where
  vertex : UnaryVertex
  shiftSlice : WordSlice
  localSlice : WordSlice
  target : Word
  shiftWidth : shiftSlice.span=vertex.width
  targetWidth : target.length=vertex.width
  localWidth : localSlice.span=1

def PhysicalBasisRead.raw (s : PhysicalBasisRead) :=
  pair s.vertex.raw (pair s.shiftSlice.src (pair s.localSlice.src s.target))

def PhysicalBasisRead.coefficient (s : PhysicalBasisRead) :=
  s.localSlice.out.headD false

theorem slice_length (a : WordSlice) : a.out.length=a.span := by
  unfold WordSlice.out
  rw [List.length_take,List.length_drop,min_eq_left (by have p:=a.room; omega)]

theorem coefficient_read_exact (s : PhysicalBasisRead) :
    s.localSlice.out = [s.coefficient] := by
  have w := (slice_length s.localSlice).trans s.localWidth
  unfold PhysicalBasisRead.coefficient
  cases z:s.localSlice.out with
  | nil => simp [z] at w
  | cons h t =>
    have empty : t=[] := by simpa [z] using w
    simp [empty]

def PhysicalBasisRead.cell (s : PhysicalBasisRead) : BasisRightCell :=
  ⟨mask s.vertex.width s.vertex.value,s.shiftSlice.out,s.target,s.coefficient,
    (Paper7.NativeDfsLeaf.MaskFile.size _ _).trans ((slice_length s.shiftSlice).trans s.shiftWidth).symm,
    (Paper7.NativeDfsLeaf.MaskFile.size _ _).trans s.targetWidth.symm⟩

/-- Extract one actual selected basis cell by physically slicing the
computed packed Walsh and parity tables. It does not require a precomputed
coefficient in the tape packet. Slice offsets are explicit in this layer. -/
theorem actual_basis_read :
    Computes PhysicalBasisRead.raw (fun s=>[decide (s.cell.edge=s.cell.target) && s.cell.coefficient]) := by
  let r := copy PhysicalBasisRead.raw
  have origin := r.first.computes.then_ (actual_unary_vertex.reindex PhysicalBasisRead.vertex)
  have shift := r.second.first.computes.then_ (actual_slice.reindex PhysicalBasisRead.shiftSlice)
  have bit_ : Computes PhysicalBasisRead.raw (fun s=>[s.coefficient]) := by
    apply (r.second.second.first.computes.then_ (actual_slice.reindex PhysicalBasisRead.localSlice)).congr
    exact coefficient_read_exact
  have cellInput : Computes PhysicalBasisRead.raw (fun s=>s.cell.raw) :=
    origin.both (shift.both (r.second.second.second.computes.both bit_))
  exact cellInput.then_ (actual_right_cell.reindex PhysicalBasisRead.cell)

#print axioms actual_basis_read
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open Paper7.NativePublicNumbers (quotient_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SharpETH.GeneralSender.TannerZip (WordSlice)

private theorem term2 {α : Type} (src : α→Word) (x y : α→Nat)
    (a : Prints src (fun s=>tally (x s))) (b : Prints src (fun s=>tally (y s)))
    (e : Term 2) :
    Prints src (fun s=>tally (e.eval (![x s,y s]))) := by
  apply term src (by decide : 2≤252) (fun s=>![x s,y s]) _ e
  intro i
  fin_cases i
  · exact a
  · exact b

private theorem mult {α : Type} {src : α→Word} (x y : α→Nat)
    (a : Prints src (fun s=>tally (x s))) (b : Prints src (fun s=>tally (y s))) :
    Prints src (fun s=>tally (x s*y s)) := by
  apply (term2 src x y a b ((Term.var 0 : Term 2).times (.var 1))).congr
  intro s
  rw [Term.times_value]
  rfl

structure BasisColumn where
  width : Nat
  degree : Nat
  degree_pos : 0<degree
  rows : Nat
  row : Fin rows
  col : Nat
  origin_fit : col/degree<2^width
  target : Word
  target_fit : target.length=width
  shiftTable : Word
  localTable : Word
  shiftSize : shiftTable.length=degree*width
  localSize : localTable.length=rows*degree

def BasisColumn.raw (s : BasisColumn) :=
  pair (tally s.width) (pair (tally s.degree) (pair (tally s.row.val) (pair (tally s.col)
    (pair s.target (pair s.shiftTable s.localTable)))))

def BasisColumn.origin (s : BasisColumn) := s.col/s.degree
def BasisColumn.port (s : BasisColumn) := s.col%s.degree
def BasisColumn.shiftOffset (s : BasisColumn) := s.port*s.width
def BasisColumn.localOffset (s : BasisColumn) := s.row.val*s.degree+s.port

def BasisColumn.read_ (s : BasisColumn) : PhysicalBasisRead :=
  ⟨⟨s.width,s.origin,s.origin_fit⟩,
    ⟨s.shiftOffset,s.width,s.shiftTable,by
      rw [s.shiftSize,BasisColumn.shiftOffset,←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.mod_lt _ s.degree_pos))⟩,
    ⟨s.localOffset,1,s.localTable,by
      rw [s.localSize,BasisColumn.localOffset]
      have q := Nat.mul_le_mul_right s.degree (Nat.succ_le_of_lt s.row.isLt)
      rw [Nat.succ_mul] at q
      have h := Nat.mod_lt s.col s.degree_pos
      unfold BasisColumn.port
      omega⟩,
    s.target,rfl,s.target_fit,rfl⟩

/-- Real numeric loading for one shortened coefficient: measured column is
divided by the measured positive degree, not an advised port or index. -/
theorem actual_basis_column_source :
    Prints BasisColumn.raw (fun s=>s.read_.raw) := by
  let f := copy BasisColumn.raw
  let v := f.first
  let D := f.second.first
  let rr := f.second.second.first
  let cc := f.second.second.second.first
  let tail := f.second.second.second.second
  have ox : Prints BasisColumn.raw (fun s=>tally s.origin) :=
    quotient_from BasisColumn.raw BasisColumn.col BasisColumn.degree BasisColumn.degree_pos cc D
  have back := mult BasisColumn.origin BasisColumn.degree ox D
  have port : Prints BasisColumn.raw (fun s=>tally s.port) := by
    apply (term2 BasisColumn.raw BasisColumn.col
      (fun s=>s.origin*s.degree) cc back ((Term.var 0 : Term 2).minus (.var 1))).congr
    intro s
    apply congrArg tally
    change s.col-s.origin*s.degree=s.port
    unfold BasisColumn.port BasisColumn.origin
    have a := Nat.mod_add_div s.col s.degree
    rw [Nat.mul_comm s.degree] at a
    omega
  have off : Prints BasisColumn.raw (fun s=>tally s.shiftOffset) :=
    mult BasisColumn.port BasisColumn.width port v
  have base := mult (fun s : BasisColumn=>s.row.val) BasisColumn.degree rr D
  have lo : Prints BasisColumn.raw (fun s=>tally s.localOffset) :=
    term2 BasisColumn.raw (fun s=>s.row.val*s.degree) BasisColumn.port base port
      ((Term.var 0 : Term 2).plus (.var 1))
  exact (v.both ox).both ((off.both (v.both tail.second.first)).both
    ((lo.both ((constant _ [true]).both tail.second.second)).both tail.first))

theorem actual_basis_column :
    Computes BasisColumn.raw
      (fun s=>[decide (s.read_.cell.edge=s.target) && s.read_.coefficient]) :=
  actual_basis_column_source.computes.then_ (actual_basis_read.reindex BasisColumn.read_)

#print axioms actual_basis_column_source
#print axioms actual_basis_column
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)

theorem doubled_mask_with_bit (w col : Nat) (bit : Bool) :
    mask (w+1) (2*col+bit.toNat) = bit :: mask w col := by
  have parity : decide ((2*col+bit.toNat)%2=1)=bit := by cases bit <;> simp
  have half : (2*col+bit.toNat)/2=col := by
    cases bit
    · change (2*col+0)/2=col
      omega
    · change (2*col+1)/2=col
      omega
  change decide ((2*col+bit.toNat)%2=1) ::
    Paper7.BitStream.low w ((2*col+bit.toNat)/2) [] = _
  rw [parity,half]
  rfl

structure BasisDigitRead where
  column : UnaryVertex
  coeff : Bool

def BasisDigitRead.src (s : BasisDigitRead) := pair s.column.raw [s.coeff]

/-- Output the exact low-bit-plus-column code of a physically read
incidence bit. This is the existing basis sender's doubled clause address,
including its zero-bit inert records. -/
theorem actual_basis_digit :
    Computes BasisDigitRead.src
      (fun s=>mask (s.column.width+1) (2*s.column.value+s.coeff.toNat)) := by
  let r := copy BasisDigitRead.src
  have body := r.first.computes.then_ (actual_unary_vertex.reindex BasisDigitRead.column)
  apply (r.second.computes.append body).congr
  intro s
  exact (doubled_mask_with_bit _ _ _).symm

#print axioms doubled_mask_with_bit
#print axioms actual_basis_digit
end SharpETH.GeneralSender.ClauseBank






namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (computes_trajectory)

def indexedInput {α : Type} (n : α→Nat) (ctx : α→Word) (s : α) :=
  pair (tally (n s)) (ctx s)

def indexedState {α : Type} (n : α→Nat) (ctx : α→Word) (emit : α→Nat→Word)
    (s : α) (j : Nat) :=
  pair (tally (n s-j)) (pair (tally (min j (n s)))
    (pair (ctx s) ((List.range (min j (n s))).flatMap (emit s))))

private theorem frameLen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length _ _

/-- One actual bounded append stream from an original input context and a
single measured count. Every callback sees the measured index and retained
context, not a supplied table of possible elements. The terminal callback
can emit the empty word; its result is not used. -/
theorem indexed_producer {α : Type} (n : α→Nat) (ctx : α→Word) (emit : α→Nat→Word)
    (K e : Nat) (bound : ∀ s j, j<n s → (emit s j).length≤K*((indexedInput n ctx s).length+1)^e)
    (callback_ : Computes
      (fun p : Σ s : α, Fin (n s+1) => pair (tally (n p.1-p.2.val)) (pair (tally p.2.val) (ctx p.1)))
      (fun p=>emit p.1 p.2.val)) :
    Computes (indexedInput n ctx)
      (fun s=>(List.range (n s)).flatMap (emit s)) := by
  let N (s : α) := n s+1
  let tr := indexedState n ctx emit
  let start := copy (indexedInput n ctx)
  have init : Prints (indexedInput n ctx) (fun s=>tr s 0) := by
    apply (start.first.both ((constant _ []).both (start.second.both (constant _ [])))).congr
    intro s; simp [tr,indexedState,tally]
  have call_ : Computes (fun p : Σ s : α, Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    let src (p : Σ s : α,Fin (N s)) := false::tr p.1 p.2.val
    let raw := dropOne (fun _ : Σ s : α,Fin (N s)=>false) (fun p=>tr p.1 p.2.val)
    have eq (p : Σ s : α,Fin (N s)) : min p.2.val (n p.1)=p.2.val := by
      apply min_eq_left
      have h := p.2.isLt
      dsimp [N] at h
      omega
    have cnt : Prints src (fun p : Σ s : α,Fin (N s)=>tally p.2.val) :=
      raw.second.first.congr (fun p=>congrArg tally (eq p))
    have rem : Prints src (fun p : Σ s : α,Fin (N s)=>tally (n p.1-p.2.val)) := raw.first
    have next : Prints src (fun p : Σ s : α,Fin (N s)=>tally (p.2.val+1)) := (cnt.append (constant _ [true])).congr (fun _=>by rw [tally,tally,List.replicate_succ'])
    have dec : Prints src (fun p : Σ s : α,Fin (N s)=>tally (n p.1-(p.2.val+1))) := by
      let v (p : Σ s : α,Fin (N s)) := n p.1-(p.2.val+1)
      have w : Prints src (fun p=>tally (v p+1)) := by
        apply (rem.ifEmpty (constant _ [true]) rem).congr
        intro p
        cases z:n p.1-p.2.val with
        | zero => simp [tally,v,show n p.1-(p.2.val+1)=0 by omega]
        | succ h =>
          have same : v p = h := by dsimp [v]; omega
          simp [tally,same]
      exact w.then_ (predecessor v)
    have make_ : Prints src (fun p : Σ s : α,Fin (N s)=>pair (tally (n p.1-p.2.val)) (pair (tally p.2.val) (ctx p.1))) :=
      rem.both (cnt.both raw.second.second.first)
    have item := make_.computes.then_ callback_
    have merge := raw.second.second.second.computes.append item
    have full := dec.computes.both (next.computes.both (raw.second.second.first.computes.both merge))
    have sign : Prints src (fun p : Σ s : α,Fin (N s)=>[decide (p.2.val+1=N p.1)]) := by
      apply (rem.ifEmpty (constant _ [true]) (constant _ [false])).congr
      intro p
      have h := p.2.isLt
      change p.2.val < n p.1+1 at h
      by_cases z : p.2.val=n p.1
      · simp [N,z,tally]
      · have h1 : n p.1-p.2.val≠0 := by omega
        have h2 : p.2.val+1≠n p.1+1 := by omega
        simp [N,h1,z,tally]
    apply (sign.computes.append (SharpUpper.Canonical.Loop.Computes.selectEmpty rem.computes raw.computes full)).congr
    intro p
    have h := p.2.isLt
    change p.2.val<n p.1+1 at h
    by_cases z : p.2.val=n p.1
    · have zz : min (p.2.val+1) (n p.1)=n p.1 := min_eq_right (by omega)
      simp [tr,indexedState,z,tally]
    · have h1 : n p.1-p.2.val≠0 := by omega
      have h2 : p.2.val+1≤n p.1 := by omega
      have nxt : List.range (p.2.val+1) = List.range p.2.val ++ [p.2.val] := List.range_succ
      simp [tr,indexedState,eq p,min_eq_left h2,h1,tally,nxt]
  have len (s : α) (j : Nat) : (tr s j).length =
      2*(n s-j)+2*min j (n s)+2*(ctx s).length+3+
        ((List.range (min j (n s))).flatMap (emit s)).length := by
    change (pair (tally (n s-j)) (pair (tally (min j (n s)))
      (pair (ctx s) ((List.range (min j (n s))).flatMap (emit s))))).length = _
    rw [frameLen,frameLen,frameLen]
    simp [tally]
    omega
  have growth (s : α) (j : Nat) :
      ((List.range (min j (n s))).flatMap (emit s)).length ≤
        min j (n s)*(K*((indexedInput n ctx s).length+1)^e) := by
    have cap (k : Nat) (hk : k≤n s) :
      ((List.range k).flatMap (emit s)).length ≤ k*(K*((indexedInput n ctx s).length+1)^e) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
        exact Nat.add_le_add (ih (by omega)) (bound s k (by omega))
    exact cap _ (min_le_right ..)
  let L := K+1
  let power := e+1
  have M (s : α) : (indexedInput n ctx s).length+1≤(tr s 0).length+1 := by
    rw [len]
    change (pair (tally (n s)) (ctx s)).length+1≤_
    rw [frameLen]
    simp [tally]
    omega
  have budget (s : α) (j : Nat) :
      (tr s j).length≤L*((tr s 0).length+1)^power := by
    let B := (tr s 0).length+1
    have b1 : 1≤B := Nat.succ_pos _
    have basic : 2*(n s-j)+2*min j (n s)+2*(ctx s).length+3≤B := by
      unfold B
      rw [len]
      simp
      omega
    have nB : n s≤B := by unfold B; rw [len]; simp; omega
    have large := Nat.pow_le_pow_left (M s) e
    have cells := Nat.mul_le_mul (show min j (n s)≤B from (min_le_right ..).trans nB)
      (Nat.mul_le_mul_left K large)
    have tail_ := (growth s j).trans cells
    rw [len]
    have before := Nat.add_le_add basic tail_
    refine before.trans ?_
    change B+B*(K*B^e)≤(K+1)*B^(e+1)
    have C : B≤B^(e+1) := Nat.le_self_pow (by omega) _
    calc
      B+B*(K*B^e) ≤ B^(e+1)+B*(K*B^e) := Nat.add_le_add_right C _
      _ = (K+1)*B^(e+1) := by rw [pow_succ]; ring
  have ticks (s : α) : N s≤L*((tr s 0).length+1)^power := by
    have positive : 1≤(tr s 0).length+1 := Nat.succ_pos _
    have x : (tr s 0).length+1≤((tr s 0).length+1)^power := by
      exact Nat.le_self_pow (by dsimp [power]; omega) _
    have upto : N s≤(tr s 0).length+1 := by
      rw [len]; simp [N]; omega
    exact upto.trans (x.trans (Nat.le_mul_of_pos_left _ (by dsimp [L]; omega)))
  have runs := @computes_trajectory α N tr (fun _=>Nat.succ_pos _) L power ticks
    (fun s j _=>budget s j) call_
  have close : Prints (fun s=>tr s (N s)) (fun s=>(List.range (n s)).flatMap (emit s)) := by
    apply ((copy (fun s=>tr s (N s))).second.second.second).congr
    intro s
    simp [N]
  exact init.computes.then_ (runs.then_ close.computes)

#print axioms indexed_producer
end SharpETH.GeneralSender.ClauseBank





namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)

/-- Right row, or left row with a physically generated all-zero shift
table. These are actual selected rows, not an array of trial layouts. -/
structure BasisRowJob where
  ref : BasisColumn
  cols : Nat
  cols_pos : 0<cols
  geometry : cols≤ref.degree*2^ref.width
  address : Nat
  cap : cols≤2^address

def BasisRowJob.context (s : BasisRowJob) :=
  pair (tally s.address)
    (pair (tally s.ref.width) (pair (tally s.ref.degree) (pair (tally s.ref.row.val)
      (pair s.ref.target (pair s.ref.shiftTable s.ref.localTable)))))

def BasisRowJob.input_ (s : BasisRowJob) := indexedInput BasisRowJob.cols BasisRowJob.context s

def BasisRowJob.atColumn (s : BasisRowJob) (i : Fin s.cols) : BasisColumn :=
  { s.ref with
    col := i.val
    origin_fit := (Nat.div_lt_iff_lt_mul s.ref.degree_pos).2 (by
      simpa only [Nat.mul_comm] using i.isLt.trans_le s.geometry) }

def safeColumn (s : BasisRowJob) (i : Nat) : Fin s.cols :=
  if h:i<s.cols then ⟨i,h⟩ else ⟨0,s.cols_pos⟩

def BasisRowJob.bitAt (s : BasisRowJob) (i : Fin s.cols) :=
  let c := s.atColumn i
  decide (c.read_.cell.edge=c.target) && c.read_.coefficient

def BasisRowJob.digit (s : BasisRowJob) (i : Fin s.cols) : BasisDigitRead :=
  ⟨⟨s.address,i.val,i.isLt.trans_le s.cap⟩,s.bitAt i⟩

def BasisRowJob.frameAt (s : BasisRowJob) (i : Nat) :=
  if h:i<s.cols then pair (mask (s.address+1) (2*i+(s.bitAt ⟨i,h⟩).toNat)) [] else []

/-- Actual relocated column input taken from the measured index word.
When the final loop marker is read, zero is a legal dummy column. -/
theorem actual_basis_row_tick :
    Computes (fun p : Σ s : BasisRowJob,Fin (s.cols+1) =>
      pair (tally (p.1.cols-p.2.val)) (pair (tally p.2.val) p.1.context))
      (fun p=>p.1.frameAt p.2.val) := by
  let P := Σ s : BasisRowJob,Fin (s.cols+1)
  let src := fun p : P=>pair (tally (p.1.cols-p.2.val)) (pair (tally p.2.val) p.1.context)
  let r := copy src
  let index (p : P) := safeColumn p.1 p.2.val
  have iword : Prints src (fun p=>tally (index p).val) := by
    apply (r.first.ifEmpty (constant _ []) r.second.first).congr
    intro p
    have b := p.2.isLt
    change p.2.val<p.1.cols+1 at b
    by_cases h : p.2.val<p.1.cols
    · have e : p.1.cols-p.2.val≠0 := by omega
      simp [index,safeColumn,h,tally,e]
    · have e : p.1.cols-p.2.val=0 := by omega
      simp [index,safeColumn,h,tally,e]
  let md := r.second.second.second
  have prep : Prints src (fun p=>(p.1.atColumn (index p)).raw) :=
    md.first.both (md.second.first.both
      (md.second.second.first.both (iword.both md.second.second.second)))
  have c := prep.computes.then_ (actual_basis_column.reindex
    (fun p : P=>p.1.atColumn (index p)))
  have fetch : Computes src (fun p=>(p.1.digit (index p)).src) :=
    (r.second.second.first.both iword).computes.both c
  have out := fetch.then_ (actual_basis_digit.reindex (fun p : P=>p.1.digit (index p)))
  have put := out.both (constant src []).computes
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty r.first.computes
    (constant src []).computes put).congr
  intro p
  by_cases h:p.2.val<p.1.cols
  · have b : p.1.cols-p.2.val≠0 := by omega
    simp [b,h,tally,BasisRowJob.frameAt,index,safeColumn,BasisRowJob.digit]
  · have b : p.1.cols-p.2.val=0 := by omega
    simp [b,h,tally,BasisRowJob.frameAt]

/-- Emit the original basis sender's exact ordered per-column doubled-address
word for one selected row. Only one evolving column and the two shared
physical matrices are retained apart from the requested output. -/
theorem actual_basis_row :
    Computes BasisRowJob.input_ (fun s=>(List.range s.cols).flatMap s.frameAt) := by
  apply indexed_producer BasisRowJob.cols BasisRowJob.context BasisRowJob.frameAt 3 1
  · intro s j hj
    have p (x y : Word) : (pair x y).length=2*x.length+1+y.length :=
      SharpUpper.Canonical.pair_length x y
    have support : s.address≤(indexedInput BasisRowJob.cols BasisRowJob.context s).length := by
      unfold indexedInput BasisRowJob.context
      rw [p,p]
      simp [tally]
      omega
    simp [BasisRowJob.frameAt,hj,p,size]
    omega
  · exact actual_basis_row_tick

#print axioms actual_basis_row_tick
#print axioms actual_basis_row
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open SharpUpper.Canonical.Loop (computes_trajectory)

structure CoveredPower where
  n : Nat
  cap : Nat
  bound : 2^n≤2*cap

def CoveredPower.src (s : CoveredPower) := pair (tally s.n) (tally s.cap)
def CoveredPower.state (s : CoveredPower) (j : Nat) :=
  pair (tally (s.n-j)) (pair (tally (2^min j s.n)) (tally s.cap))

abbrev PowerTick := Nat × Nat × Nat

def powerStepSrc (a : PowerTick) := false::pair (tally a.1) (pair (tally a.2.1) (tally a.2.2))
def powerStepOut (a : PowerTick) :=
  decide (a.1=0)::pair (tally (a.1-1))
    (pair (tally (if a.1=0 then a.2.1 else 2*a.2.1)) (tally a.2.2))

theorem actual_power_tick : Prints powerStepSrc powerStepOut := by
  let raw := dropOne (fun _ : PowerTick=>false) (fun a=>pair (tally a.1) (pair (tally a.2.1) (tally a.2.2)))
  let remaining := raw.first
  let product := raw.second.first
  have num : Prints powerStepSrc (fun a=>tally (a.1-1)) := by
    have up : Prints powerStepSrc (fun a=>tally (a.1-1+1)) := by
      apply (remaining.ifEmpty (constant _ [true]) remaining).congr
      intro a
      cases a.1 <;> simp [tally]
    exact up.then_ (predecessor (fun a : PowerTick=>a.1-1))
  have result : Prints powerStepSrc (fun a=>tally (if a.1=0 then a.2.1 else 2*a.2.1)) := by
    apply (remaining.ifEmpty product (product.append product)).congr
    intro a
    by_cases h:a.1=0 <;> simp [h,tally,Nat.two_mul]
  have mark : Prints powerStepSrc (fun a=>[decide (a.1=0)]) := by
    apply (remaining.ifEmpty (constant _ [true]) (constant _ [false])).congr
    intro a
    cases a.1 <;> simp [tally]
  exact mark.append (num.both (result.both raw.second.second))

/-- Generate a physical unary power of two only when its numeric size is
proven comparable to a measured available cap. This is used for the
number of vertices in the shortened basis, never for matrix ranks. -/
theorem actual_covered_power :
    Computes CoveredPower.src (fun s=>tally (2^s.n)) := by
  let N (s : CoveredPower) := s.n+1
  let tr := CoveredPower.state
  let raw := copy CoveredPower.src
  have begin : Prints CoveredPower.src (fun s=>tr s 0) := by
    simpa [tr,CoveredPower.state] using raw.first.both ((constant _ [true]).both raw.second)
  let q (p : Σ s : CoveredPower, Fin (N s)) : PowerTick :=
    (p.1.n-p.2.val,2^min p.2.val p.1.n,p.1.cap)
  have cb : Computes (fun p : Σ s : CoveredPower, Fin (N s)=>false::tr p.1 p.2.val)
      (fun p=>decide (p.2.val+1=N p.1)::tr p.1 (p.2.val+1)) := by
    apply ((actual_power_tick.reindex q).computes).congr
    intro p
    have h := p.2.isLt
    change p.2.val < p.1.n+1 at h
    have diff : p.1.n-p.2.val-1=p.1.n-(p.2.val+1) := by omega
    change (decide (p.1.n-p.2.val=0)::pair (tally (p.1.n-p.2.val-1))
      (pair (tally (if p.1.n-p.2.val=0 then 2^min p.2.val p.1.n else 2*(2^min p.2.val p.1.n)))
        (tally p.1.cap))) = _
    rw [diff]
    by_cases e:p.2.val<p.1.n
    · have z : p.1.n-p.2.val≠0 := by omega
      have j : p.2.val+1≤p.1.n := by omega
      have b : ¬ p.2.val=p.1.n := ne_of_lt e
      simp [N,b,tr,CoveredPower.state,z,min_eq_left j,min_eq_left e.le,pow_succ']
    · have z : p.1.n-p.2.val=0 := by omega
      have j : p.1.n≤p.2.val+1 := by omega
      have b : p.2.val=p.1.n := by omega
      simp [N,b,tr,CoveredPower.state]
  have len (s : CoveredPower) (j : Nat) :
      (tr s j).length = 2*(s.n-j)+2*(2^min j s.n)+s.cap+2 := by
    have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
      SharpUpper.Canonical.pair_length a b
    change (pair (tally (s.n-j)) (pair (tally (2^min j s.n)) (tally s.cap))).length = _
    rw [plen,plen]
    simp [tally]
    omega
  have space (s : CoveredPower) (j : Nat) : (tr s j).length≤5*((tr s 0).length+1)^1 := by
    have h := (Nat.pow_le_pow_right (by decide : 0<2) (min_le_right j s.n)).trans s.bound
    rw [len,len,pow_one]
    simp only [Nat.sub_zero,min_eq_left (Nat.zero_le s.n),pow_zero]
    have d := Nat.sub_le s.n j
    omega
  have runs := @computes_trajectory CoveredPower N tr (fun _=>Nat.succ_pos _) 5 1
    (by intro s; rw [len,pow_one]; simp [N]; omega) (fun s i _=>space s i) cb
  have end_ : Prints (fun s : CoveredPower=>tr s (N s)) (fun s=>tally (2^s.n)) := by
    apply ((copy (fun s : CoveredPower=>tr s (N s))).second.first).congr
    intro s
    simp [N]
  exact begin.computes.then_ (runs.then_ end_.computes)

#print axioms actual_power_tick
#print axioms actual_covered_power
end SharpETH.GeneralSender.ClauseBank





namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure BasisSide where
  half : Nat
  index : Nat
  graphTable : Word

def BasisSide.input_ (s : BasisSide) := pair (tally s.half) (pair (tally s.index) s.graphTable)

def BasisSide.out (s : BasisSide) :=
  if s.index<s.half then List.replicate s.graphTable.length false else s.graphTable

/-- The left/right basis-row selector makes the left shift table zero by
physically substituting zero for each actual source cell, using measured
row index and side size. The right table remains the original bits. -/
theorem actual_basis_side : Prints BasisSide.input_ BasisSide.out := by
  let x := copy BasisSide.input_
  let half := x.first
  let pos := x.second.first
  let data := x.second.second
  have gate : Prints BasisSide.input_ (fun s=>tally (s.half-s.index)) := by
    apply term BasisSide.input_ (by decide : 2≤252) (fun s=>![s.half,s.index]) _
      ((Term.var 0 : Term 2).minus (.var 1))
    intro j
    fin_cases j
    · exact half
    · exact pos
  have zeros : Prints BasisSide.input_ (fun s=>List.replicate s.graphTable.length false) := by
    apply (data.then_ (substitute BasisSide.graphTable (fun _=>[false]))).congr
    intro s
    rw [←List.map_eq_flatMap,List.map_const']
  apply (gate.ifEmpty data zeros).congr
  intro s
  by_cases h:s.index<s.half
  · have nz : s.half-s.index≠0 := by omega
    simp [BasisSide.out,h,nz,tally]
  · have z : s.half-s.index=0 := by omega
    simp [BasisSide.out,h,z,tally]

#print axioms actual_basis_side
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativePublicNumbers (quotient_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure MeasuredRowIndex where
  sideRows : Nat
  localRows : Nat
  localPos : 0<localRows
  index : Nat
  fit : index<sideRows+sideRows

def MeasuredRowIndex.input_ (s : MeasuredRowIndex) :=
  pair (tally s.sideRows) (pair (tally s.localRows) (tally s.index))

def MeasuredRowIndex.reduced (s : MeasuredRowIndex) :=
  if s.index<s.sideRows then s.index else s.index-s.sideRows

theorem reduced_fit (s : MeasuredRowIndex) : s.reduced<s.sideRows := by
  have h := s.fit
  unfold MeasuredRowIndex.reduced
  split <;> omega

def MeasuredRowIndex.output (s : MeasuredRowIndex) :=
  pair (tally (s.reduced/s.localRows)) (tally (s.reduced%s.localRows))

private theorem term_ {α : Type} (src : α→Word) (x y : α→Nat)
    (a : Prints src (fun s=>tally (x s))) (b : Prints src (fun s=>tally (y s)))
    (e : Term 2) :
    Prints src (fun s=>tally (e.eval (![x s,y s]))) := by
  apply term src (by decide : 2≤252) (fun s=>![x s,y s]) _ e
  intro i
  fin_cases i
  · exact a
  · exact b

/-- Physically compute the numeric vertex and tallyLocal row within either
side of the Tanner basis row axis. Input is one measured index, not the
resulting ordinal or tallyLocal-check identity. -/
theorem actual_measured_row_index :
    Prints MeasuredRowIndex.input_ MeasuredRowIndex.output := by
  let raw := copy MeasuredRowIndex.input_
  let half := raw.first
  let tallyLocal := raw.second.first
  let ix := raw.second.second
  have test : Prints MeasuredRowIndex.input_ (fun s=>tally (s.sideRows-s.index)) :=
    term_ MeasuredRowIndex.input_ _ _ half ix ((Term.var 0 : Term 2).minus (.var 1))
  have sub : Prints MeasuredRowIndex.input_ (fun s=>tally (s.index-s.sideRows)) :=
    term_ MeasuredRowIndex.input_ _ _ ix half ((Term.var 0 : Term 2).minus (.var 1))
  have p : Prints MeasuredRowIndex.input_ (fun s=>tally s.reduced) := by
    apply (test.ifEmpty sub ix).congr
    intro s
    by_cases h : s.index<s.sideRows
    · have ne : s.sideRows-s.index≠0 := by omega
      simp [h,ne,tally,MeasuredRowIndex.reduced]
    · have zero : s.sideRows-s.index=0 := by omega
      simp [h,zero,tally,MeasuredRowIndex.reduced]
  let q (s : MeasuredRowIndex) := s.reduced/s.localRows
  have z := quotient_from MeasuredRowIndex.input_ MeasuredRowIndex.reduced
    MeasuredRowIndex.localRows MeasuredRowIndex.localPos p tallyLocal
  have back : Prints MeasuredRowIndex.input_ (fun s=>tally (q s*s.localRows)) := by
    apply (term_ MeasuredRowIndex.input_ _ _ z tallyLocal ((Term.var 0 : Term 2).times (.var 1))).congr
    intro s
    rw [Term.times_value]
    rfl
  have r : Prints MeasuredRowIndex.input_ (fun s=>tally (s.reduced%s.localRows)) := by
    apply (term_ MeasuredRowIndex.input_ _ _ p back ((Term.var 0 : Term 2).minus (.var 1))).congr
    intro s
    apply congrArg tally
    change s.reduced-q s*s.localRows=s.reduced%s.localRows
    have e := Nat.mod_add_div s.reduced s.localRows
    unfold q
    rw [Nat.mul_comm s.localRows] at e
    omega
  exact z.both r

#print axioms reduced_fit
#print axioms actual_measured_row_index
end SharpETH.GeneralSender.ClauseBank


namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)

structure AllRowsInput where
  m : Nat
  mPos : 0<m
  addr : Nat
  addrFit : m≤2^addr
  w : Nat
  D : Nat
  posD : 0<D
  t : Nat
  posT : 0<t
  mFit : m≤D*2^w
  graph : Word
  local_ : Word
  graphSize : graph.length=D*w
  localSize : local_.length=t*D

def AllRowsInput.half (s : AllRowsInput) := 2^s.w*s.t
def AllRowsInput.count (s : AllRowsInput) := s.half+s.half
def AllRowsInput.context (s : AllRowsInput) :=
  pair (tally s.m) (pair (tally s.addr) (pair (tally s.w) (pair (tally s.D)
    (pair (tally s.t) (pair (tally s.half) (pair s.graph s.local_))))))
def AllRowsInput.raw (s : AllRowsInput) := indexedInput AllRowsInput.count AllRowsInput.context s

theorem all_count_pos (s : AllRowsInput) : 0<s.count := by
  have p := Nat.mul_pos (Nat.two_pow_pos s.w) s.posT
  unfold AllRowsInput.count
  change 0<2^s.w*s.t+(2^s.w*s.t)
  omega

def AllRowsInput.atRow (s : AllRowsInput) (i : Fin s.count) : MeasuredRowIndex :=
  ⟨s.half,s.t,s.posT,i.val,i.isLt⟩
def AllRowsInput.vertex (s : AllRowsInput) (i : Fin s.count) : UnaryVertex :=
  ⟨s.w,(s.atRow i).reduced/s.t,(Nat.div_lt_iff_lt_mul s.posT).2 (reduced_fit (s.atRow i))⟩
def AllRowsInput.side (s : AllRowsInput) (i : Fin s.count) : BasisSide :=
  ⟨s.half,i.val,s.graph⟩
def AllRowsInput.row (s : AllRowsInput) (i : Fin s.count) : BasisRowJob :=
  ⟨⟨s.w,s.D,s.posD,s.t,⟨(s.atRow i).reduced%s.t,Nat.mod_lt _ s.posT⟩,0,by simp,
    mask s.w (s.vertex i).value,by rw [size],(s.side i).out,s.local_,by
      by_cases h:i.val<s.half <;> simp [BasisSide.out,AllRowsInput.side,h,s.graphSize],
    s.localSize⟩,
    s.m,s.mPos,s.mFit,s.addr,s.addrFit⟩

def safeRow (s : AllRowsInput) (j : Nat) : Fin s.count :=
  if h:j<s.count then ⟨j,h⟩ else ⟨0,all_count_pos s⟩
def AllRowsInput.emit (s : AllRowsInput) (j : Nat) :=
  if h:j<s.count then pair ((List.range s.m).flatMap (s.row ⟨j,h⟩).frameAt) [] else []

/-- Convert one measured row number to actual packed-basis row output. -/
theorem actual_basis_rows_tick :
    Computes (fun p : Σ s : AllRowsInput,Fin (s.count+1)=>
      pair (tally (p.1.count-p.2.val)) (pair (tally p.2.val) p.1.context))
      (fun p=>p.1.emit p.2.val) := by
  let P := Σ s : AllRowsInput,Fin (s.count+1)
  let raw := fun p : P=>pair (tally (p.1.count-p.2.val)) (pair (tally p.2.val) p.1.context)
  let r := copy raw
  let id_ (p : P) := safeRow p.1 p.2.val
  let case_ (p : P) := p.1.row (id_ p)
  have ix : Prints raw (fun p=>tally (id_ p).val) := by
    apply (r.first.ifEmpty (constant _ []) r.second.first).congr
    intro p
    by_cases h:p.2.val<p.1.count
    · have z : p.1.count-p.2.val≠0 := by omega
      simp [id_,safeRow,h,z,tally]
    · have z : p.1.count-p.2.val=0 := by omega
      simp [id_,safeRow,h,z,tally]
  let x := r.second.second
  let m := x.first
  let a := x.second.first
  let w := x.second.second.first
  let d := x.second.second.second.first
  let t := x.second.second.second.second.first
  let half := x.second.second.second.second.second.first
  let entries := x.second.second.second.second.second.second
  have num : Prints raw (fun p=>(p.1.atRow (id_ p)).input_) := half.both (t.both ix)
  have indexes := num.then_ (actual_measured_row_index.reindex (fun p : P=>p.1.atRow (id_ p)))
  have v : Prints raw (fun p=>(p.1.vertex (id_ p)).raw) := w.both indexes.first
  have target := v.computes.then_ (actual_unary_vertex.reindex (fun p : P=>p.1.vertex (id_ p)))
  have s : Prints raw (fun p=>(p.1.side (id_ p)).input_) := half.both (ix.both entries.first)
  have shifts := s.then_ (actual_basis_side.reindex (fun p : P=>p.1.side (id_ p)))
  have prepare : Computes raw (fun p=>(case_ p).input_) :=
    m.computes.both (a.computes.both (w.computes.both
      (d.computes.both (indexes.second.computes.both
        (target.both (shifts.computes.both entries.second.computes))))))
  have emit_ := prepare.then_ (actual_basis_row.reindex case_)
  have emitFrame := emit_.both (constant raw []).computes
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty r.first.computes
    (constant raw []).computes emitFrame).congr
  intro p
  by_cases h:p.2.val<p.1.count
  · have z : p.1.count-p.2.val≠0 := by omega
    simp [AllRowsInput.emit,h,z,tally,case_,id_,safeRow,AllRowsInput.row]
  · have z : p.1.count-p.2.val=0 := by omega
    simp [AllRowsInput.emit,h,z,tally]

/-- Uniform physical export of all shortened basis rows from the packed
selected matrices and measured row axis. The matrix bits alone, not
an already expanded list of coefficients, are read by the controller. -/
theorem actual_all_basis_rows :
    Computes AllRowsInput.raw (fun s=>(List.range s.count).flatMap s.emit) := by
  apply indexed_producer AllRowsInput.count AllRowsInput.context AllRowsInput.emit 8 2
  · intro s j hj
    let r := s.row ⟨j,hj⟩
    have plen (a b : Word) : (pair a b).length=2*a.length+1+b.length :=
      SharpUpper.Canonical.pair_length a b
    have len (h : Nat) : ((List.range h).flatMap r.frameAt).length ≤ h*(2*s.addr+3) := by
      induction h with
      | zero => simp
      | succ h ih =>
        have cell : (r.frameAt h).length≤2*s.addr+3 := by
          by_cases hf : h<r.cols
          · rw [BasisRowJob.frameAt,dif_pos hf,plen,size,List.length_nil]
            change 2*(s.addr+1)+1+0≤_
            omega
          · simp [BasisRowJob.frameAt,hf]
        rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
        exact Nat.add_le_add ih cell
    let n := (indexedInput AllRowsInput.count AllRowsInput.context s).length
    have rawM : s.m≤n := by
      unfold n indexedInput AllRowsInput.context
      rw [plen,plen]
      simp [tally]
      omega
    have rawA : s.addr≤n := by
      unfold n indexedInput AllRowsInput.context
      rw [plen,plen,plen]
      simp [tally]
      omega
    have prod := Nat.mul_le_mul rawM (show 2*s.addr+3≤2*n+3 by omega)
    have estimate := (len s.m).trans prod
    rw [AllRowsInput.emit,dif_pos hj,plen,List.length_nil]
    change 2*((List.range s.m).flatMap r.frameAt).length+1+0≤8*(n+1)^2
    nlinarith
  · exact actual_basis_rows_tick

#print axioms actual_all_basis_rows
#print axioms all_count_pos
#print axioms actual_basis_rows_tick
end SharpETH.GeneralSender.ClauseBank



namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryLocal

structure BasisPrelude (k : Nat) where
  witness : GeneratedWitnesses k
  addr : Nat
  addrFit : witness.leaf.m≤2^addr

def BasisPrelude.raw {k : Nat} (s : BasisPrelude k) :=
  pair (tally s.addr) s.witness.raw

private theorem posB {k : Nat} (s : BasisPrelude k) : 0<s.witness.leaf.B k := by
  unfold TannerLeaf.B certifiedB occurrenceCap
  positivity

def BasisPrelude.job {k : Nat} (s : BasisPrelude k) : AllRowsInput :=
  let leaf := s.witness.leaf
  let m := leaf.m
  let B := leaf.B k
  ⟨m,leaf.property.2,s.addr,s.addrFit,
   dimension m B,degree m B,degree_pos leaf.property.2 (posB s),localRows m B,
   Nat.zero_lt_succ _,
   by simpa only [Nat.mul_comm] using graph_edge_lower leaf.property.2 (posB s),
   s.witness.graphBytes,s.witness.localBytes, by simp only [GeneratedWitnesses.graphBytes,size,graphMeta,m,B,leaf],
   by simp only [GeneratedWitnesses.localBytes,size,localMeta,m,B,leaf]⟩

def BasisPrelude.power {k : Nat} (s : BasisPrelude k) : CoveredPower :=
  ⟨s.job.w,s.job.m,by
    have positive := s.job.posD
    have big := graph_edge_upper s.witness.leaf.property.2 (posB s)
    have prod : 2^s.job.w≤2^s.job.w*s.job.D := Nat.le_mul_of_pos_right _ positive
    exact prod.trans (Nat.le_of_lt big)⟩

/-- The only extra caller field is the actual rank-address width. All
geometry and row counts are rebuilt from original retained canonical
bytes with both real packed matrix results. -/
theorem actual_basis_header (k : Nat) :
    Computes (BasisPrelude.raw (k:=k)) (fun s=>s.job.raw) := by
  let r := copy (BasisPrelude.raw (k:=k))
  let fromLeaf : Prints (BasisPrelude.raw (k:=k)) (fun s=>leafWire s.witness.leaf) := r.second.first
  let dims := fromLeaf.then_ ((measured_tanner k).reindex (fun s : BasisPrelude k=>s.witness.leaf))
  have m : Prints (BasisPrelude.raw (k:=k)) (fun s=>tally s.job.m) :=
    fromLeaf.then_ (SharpUpper.Canonical.Physical.CPCursor.prints_dimensions_and_body.second.first.reindex
      (fun s : BasisPrelude k=>s.witness.leaf.val))
  let w := dims.second.second.first
  let D := dims.second.first
  let t := dims.second.second.second.first
  have inpower : Prints (BasisPrelude.raw (k:=k)) (fun s=>s.power.src) := w.both m
  have V := inpower.computes.then_ (actual_covered_power.reindex BasisPrelude.power)
  let pairMul (s : BasisPrelude k) := (2^s.job.w,s.job.t)
  have Vt := V.both t.computes
  have mul : Prints (fun s : BasisPrelude k=>pair (tally ((pairMul s).1)) (tally ((pairMul s).2)))
      (fun s=>tally (s.job.half)) := by
    let src := fun s : BasisPrelude k=>pair (tally ((pairMul s).1)) (tally ((pairMul s).2))
    let p := copy src
    have h : Prints src (fun s=>tally (((Term.var 0 : Term 2).times (.var 1)).eval
        (![(pairMul s).1,(pairMul s).2]))) := by
      apply term src (by decide : 2≤252) (fun s=>![(pairMul s).1,(pairMul s).2]) _
        ((Term.var 0 : Term 2).times (.var 1))
      intro j
      fin_cases j
      · exact p.first
      · exact p.second
    apply h.congr
    intro s
    rw [Term.times_value]
    rfl
  have half := Vt.then_ mul.computes
  have count : Computes (BasisPrelude.raw (k:=k)) (fun s=>tally s.job.count) := by
    apply (half.append half).congr
    intro s
    simp [AllRowsInput.count,tally]
  exact count.both (m.computes.both (r.first.computes.both (w.computes.both
    (D.computes.both (t.computes.both (half.both r.second.second.computes))))))

/-- Exact greedy ABI basis field: B is reread from canonical source; each
basis row is physically emitted from the generated packed candidates. -/
theorem actual_basis_payload_from_packed (k : Nat) :
    Computes (BasisPrelude.raw (k:=k)) (fun s=>
      pair (tally (s.witness.leaf.B k)) ((List.range s.job.count).flatMap s.job.emit)) := by
  let r := copy (BasisPrelude.raw (k:=k))
  let measure := (actual_canonical_B k).reindex
    (fun s : BasisPrelude k=>⟨s.witness.leaf.val,s.witness.leaf.property.1⟩)
  have B : Prints (BasisPrelude.raw (k:=k)) (fun s=>tally (s.witness.leaf.B k)) :=
    r.second.first.then_ measure
  have bank := (actual_basis_header k).then_ (actual_all_basis_rows.reindex BasisPrelude.job)
  exact B.computes.both bank

#print axioms actual_basis_payload_from_packed
#print axioms actual_basis_header
end SharpETH.GeneralSender.ClauseBank









namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence
open SharpETH.GeneralSender.TannerBits (BasisRightCell)

theorem shortened_port_num (m B : Nat) (hm : 0<m) (hb : 0<B) (i : Fin m) :
    (embedColumns m B hm hb i).2.val = i.val%degree m B := rfl

/-- The actual input point (packed witnesses and measured counters) for
one entry of the original shortened parity basis. -/
def selectedRightColumn (m B : Nat) (hm : 0<m) (hb : 0<B)
    (g l : Nat) (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) : BasisColumn :=
  ⟨dimension m B,degree m B,degree_pos hm hb,localRows m B,r,i.val,
   (Nat.div_lt_iff_lt_mul (degree_pos hm hb)).2 (i.isLt.trans_le (graph_edge_lower hm hb)),
   mask (dimension m B) (cubeNumber v),by rw [size],
   mask (degree m B*dimension m B) g,
   mask (localRows m B*degree m B) l,by rw [size],by rw [size]⟩

theorem selectedRightColumn_agrees (m B : Nat) (hm : 0<m) (hb : 0<B)
    (g l : Nat) (gf : g<2^(degree m B*dimension m B))
    (lf : l<2^(localRows m B*degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let s := selectedRightColumn m B hm hb g l v r i
    (decide (s.read_.cell.edge=s.target) && s.read_.coefficient) =
    selectedChecks m B hm hb
      (shiftAt (dimension m B) (degree m B) g)
      (matrixAt (localRows m B) (degree m B) l) (.inr (v,r)) i := by
  let d := degree m B
  let w := dimension m B
  let q := (embedColumns m B hm hb i).2
  let sh := shiftAt w d g q
  rw [numbered_right_coefficient]
  let s := selectedRightColumn m B hm hb g l v r i
  change (decide (s.read_.cell.edge=s.target) && s.read_.coefficient) =
      (decide ((i.val/d ^^^ cubeNumber sh)=cubeNumber v) && matrixAt (localRows m B) d l r q)
  have p : q.val=i.val%d := shortened_port_num m B hm hb i
  have shifted : s.read_.shiftSlice.out=packedRow d w g q.val := by
    change ((mask (d*w) g).drop (i.val%d*w)).take w=_
    rw [packedRow,p,Nat.mul_comm w]
  have e : s.read_.cell.edge=mask w (i.val/d ^^^ cubeNumber sh) := by
    change List.zipWith Bool.xor (mask w (i.val/d)) s.read_.shiftSlice.out=_
    rw [shifted,packed_shift_numeric d w g gf q,mask_xor_exact]
  have a : i.val/d ^^^ cubeNumber sh < 2^w := Nat.xor_lt_two_pow s.origin_fit (cubeNumber_lt sh)
  have bit_ : s.read_.coefficient=matrixAt (localRows m B) d l r q := by
    change (((mask (localRows m B*d) l).drop (r.val*d+i.val%d)).take 1).headD false = _
    rw [←p]
    exact packed_local_coefficient (localRows m B) d l lf r q
  rw [bit_,e]
  congr 1
  exact decide_eq_decide.mpr (mask_bounded_injective _ _ _ a (cubeNumber_lt v))

theorem zero_shift_numeric (d w : Nat) (j : Fin d) :
    cubeNumber (shiftAt w d 0 j)=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<w
  · simpa only [Nat.zero_testBit] using shiftAt_rank_bit w d 0 (Nat.two_pow_pos _) j ⟨i,h⟩
  · rw [Nat.testBit_lt_two_pow ((cubeNumber_lt (shiftAt w d 0 j)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))]
    simp

theorem selectedLeftColumn_agrees (m B : Nat) (hm : 0<m) (hb : 0<B)
    (g l : Nat) (lf : l<2^(localRows m B*degree m B))
    (v : Cube (dimension m B)) (r : Fin (localRows m B)) (i : Fin m) :
    let s := selectedRightColumn m B hm hb 0 l v r i
    (decide (s.read_.cell.edge=s.target) && s.read_.coefficient) =
    selectedChecks m B hm hb
      (shiftAt (dimension m B) (degree m B) g)
      (matrixAt (localRows m B) (degree m B) l) (.inl (v,r)) i := by
  dsimp only
  rw [selectedRightColumn_agrees m B hm hb 0 l (Nat.two_pow_pos _) lf]
  rw [numbered_left_coefficient,numbered_right_coefficient,zero_shift_numeric,Nat.xor_zero]

#print axioms zero_shift_numeric
#print axioms selectedLeftColumn_agrees
#print axioms shortened_port_num
#print axioms selectedRightColumn_agrees
end SharpETH.GeneralSender.ClauseBank





namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)

private theorem ofFn_flatMap {α β : Type} {n : Nat} (f : Fin n→α) (g : α→List β) :
    (List.ofFn f).flatMap g = (List.ofFn (fun j=>g (f j))).flatMap id := by
  rw [List.ofFn_comp' f g,List.flatMap_map]
  rfl

private theorem range_flatMap_ofFn {α : Type} (n : Nat) (f : Nat→List α) :
    (List.range n).flatMap f = (List.ofFn (fun j : Fin n=>f j.val)).flatMap id := by
  have eq : List.range n=List.ofFn (fun j : Fin n=>j.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp [List.getElem_range,List.getElem_ofFn]
  rw [eq]
  exact ofFn_flatMap _ f

def exactBasisBank (w q m : Nat) (coef : Fin q→Fin m→Bool) : Word :=
  rowBank (List.ofFn (fun j : Fin q=>
    rowBank (List.ofFn (fun i : Fin m=>
      mask (w+1) (2*i.val+(coef j i).toNat)))))

/-- Serializer content identity independent of how numeric coefficients
are proven. This preserves every physical column, including zero bits
and repeated incidence patterns. -/
theorem exact_basis_bank_if (s : AllRowsInput)
    (coef : Fin s.count→Fin s.m→Bool)
    (h : ∀ j i, (s.row j).bitAt i=coef j i) :
    (List.range s.count).flatMap s.emit=exactBasisBank s.addr s.count s.m coef := by
  unfold exactBasisBank rowBank SharpUpper.Canonical.serial
  rw [range_flatMap_ofFn]
  conv_rhs => rw [ofFn_flatMap]
  apply congrArg (List.flatMap id)
  apply congrArg List.ofFn
  funext j
  rw [AllRowsInput.emit,dif_pos j.isLt]
  congr 1
  rw [range_flatMap_ofFn]
  conv_rhs => rw [ofFn_flatMap]
  apply congrArg (List.flatMap id)
  apply congrArg List.ofFn
  funext i
  have b : i.val<(s.row j).cols := i.isLt
  rw [BasisRowJob.frameAt,dif_pos b]
  exact congrArg (fun z=>pair (mask (s.addr+1) (2*i.val+z.toNat)) []) (h j i)

#print axioms exact_basis_bank_if
end SharpETH.GeneralSender.ClauseBank



namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure BasisLauncher (k : Nat) where
  leaf : TannerLeaf
  addr : Nat
  fit : leaf.m≤2^addr

def BasisLauncher.raw {k : Nat} (s : BasisLauncher k) :=
  pair (tally s.addr) (leafWire s.leaf)

def BasisLauncher.prep {k : Nat} (s : BasisLauncher k) : BasisPrelude k :=
  ⟨canonicalWitness k s.leaf,s.addr,s.fit⟩

def BasisLauncher.result {k : Nat} (s : BasisLauncher k) : Word :=
  pair (tally (s.leaf.B k)) ((List.range s.prep.job.count).flatMap s.prep.job.emit)

/-- Same ordinary run sends measured-width positive raw CNF through both
source-native first-rank selectors and through the complete packed basis
serializer. The extra width field is the actual downstream ABI width, not
a matrix or chosen numeric witness. -/
theorem actual_canonical_basis_launcher (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∀ s : BasisLauncher k, ∃ t W : Nat,
      FileCall.Returns D d (Fields.word s.raw) (Fields.word s.result) t W := by
  obtain ⟨G,g,run⟩ := actual_both_source_searches k
  let raw := BasisLauncher.raw (k:=k)
  let looked (s : BasisLauncher k) := (canonicalWitness k s.leaf).raw
  have ask : Prints raw (fun s=>leafWire s.leaf) := (copy raw).second
  let r := copy (fun s : BasisLauncher k=>pair (looked s) (raw s))
  have keep : Prints (fun s=>pair (looked s) (raw s)) (fun s=>s.prep.raw) :=
    r.second.first.both r.first
  obtain ⟨P,p,A,a,swap⟩ := callback ask keep G g
  obtain ⟨Q,q,B,b,emit_⟩ := actual_basis_payload_from_packed k
  refine ⟨call P p Q,slot p q,?_⟩
  intro s
  obtain ⟨t,W,found⟩ := run s.leaf
  obtain ⟨u,hu,prepared⟩ := swap s t W found
  obtain ⟨v,hv,written⟩ := emit_ s.prep
  obtain ⟨elapsed,hElapsed,done⟩ := FileCall.executed P p Q q _ _ _ u v _ _ prepared written
  exact ⟨elapsed,_,done⟩

#print axioms actual_canonical_basis_launcher
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

/-- Exact overhead decomposition when the two first-rank selectors are
installed as one checked subroutine. This does not assume the expensive
rank query clock is only polynomial in source length. -/
theorem attach_canonical_basis_launcher (k : Nat) (G : Decider) (g : Fin G.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ A a B b : Nat,
      ∀ (s : BasisLauncher k) (t W : Nat),
        FileCall.Returns G g (Fields.word (leafWire s.leaf))
          (Fields.word (canonicalWitness k s.leaf).raw) t W →
        let P := A*(s.raw.length+(canonicalWitness k s.leaf).raw.length+1)^a
        let Q := B*(s.prep.raw.length+1)^b
        ∃ u ≤ P+t+1+Q,
          FileCall.Returns Z z (Fields.word s.raw) (Fields.word s.result) u (max (P+W) Q) := by
  let raw := BasisLauncher.raw (k:=k)
  let looked (s : BasisLauncher k) := (canonicalWitness k s.leaf).raw
  have ask : Prints raw (fun s=>leafWire s.leaf) := (copy raw).second
  let r := copy (fun s : BasisLauncher k=>pair (looked s) (raw s))
  have keep : Prints (fun s=>pair (looked s) (raw s)) (fun s=>s.prep.raw) :=
    r.second.first.both r.first
  obtain ⟨P,p,A,a,swap⟩ := callback ask keep G g
  obtain ⟨Q,q,B,b,emit_⟩ := actual_basis_payload_from_packed k
  refine ⟨call P p Q,slot p q,A,a,B,b,?_⟩
  intro s t W found overhead final
  obtain ⟨u,hu,prepared⟩ := swap s t W found
  obtain ⟨v,hv,written⟩ := emit_ s.prep
  obtain ⟨elapsed,hElapsed,done⟩ := FileCall.executed P p Q q _ _ _ u v _ _ prepared written
  exact ⟨elapsed,hElapsed.trans (Nat.add_le_add (Nat.add_le_add_right hu 1) hv),done⟩

#print axioms attach_canonical_basis_launcher
end SharpETH.GeneralSender.ClauseBank
