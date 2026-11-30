import BinaryDivTick
import CanonicalSerialStep
import Paper7.NativeDfsFileSplit

namespace SharpETH.GeneralSender.DivLoop
open Paper7 NativeDfsControl Files NativeBinary FinitePrecision
open SharpUpper.Canonical.Loop (computes_trajectory)
open DivTick
open NativeDfsLeaf.MaskFile (takeBit)

structure State where
  w : Nat
  r : Word w
  d : Word (w+1)
  rest : List Bool
  q : List Bool
  small : r.val < d.val
  cap : d.val ≤ 2^w

def State.file (s : State) : List Bool :=
  pair (tally s.w) (pair (encode (s.w+1) s.d) (pair (encode s.w s.r) (pair s.rest s.q)))
def State.tick (s : State) : Tick := ⟨s.w,s.r,s.d,s.rest.headD false,s.small⟩
def State.rem (s : State) := s.tick.total % s.d.val
theorem State.rem_lt (s : State) : s.rem < s.d.val :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt s.small)

def State.next (s : State) : State :=
  if s.rest.isEmpty then s else
    ⟨s.w,(s.rem : Word s.w),s.d,s.rest.tail,
     decide (s.d.val≤s.tick.total)::s.q,
     by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (s.rem_lt.trans_le s.cap)]; exact s.rem_lt,
     s.cap⟩

theorem low_extend (w n : Nat) :
    BitStream.low (w+1) n [] = BitStream.low w n [decide ((n/2^w)%2=1)] := by
  induction w generalizing n with
  | zero => simp [BitStream.low]
  | succ w ih =>
    change decide (n%2=1)::BitStream.low (w+1) (n/2) [] =
      decide (n%2=1)::BitStream.low w (n/2) [decide ((n/2^(w+1))%2=1)]
    rw [ih]
    rw [Nat.div_div_eq_div_mul,←pow_succ']

theorem low_suffix (w n : Nat) (tail : List Bool) :
    BitStream.low w n tail = BitStream.low w n [] ++ tail := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp only [BitStream.low,List.cons_append,List.cons.injEq,true_and]; exact ih _

theorem widen_rem (s : State) :
    BitStream.low (s.w+1) s.rem [] = encode s.w (s.rem : Word s.w) ++ [false] := by
  rw [low_extend,low_suffix,encode_cast,Nat.div_eq_of_lt (s.rem_lt.trans_le s.cap)]
  rfl

theorem step : Computes (fun s : State=>false::s.file)
    (fun s=>s.rest.isEmpty::s.next.file) := by
  let src := fun s : State=>false::s.file
  have raw : Prints src State.file := dropOne (fun _=>false) State.file
  let w := raw.first
  let d := raw.second.first
  let r := raw.second.second.first
  let rest := raw.second.second.second.first
  let q := raw.second.second.second.second
  have tagged : Prints src (fun s=>s.rest.headD false::s.rest.tail) := by
    apply (rest.ifEmpty (constant src [false]) rest).congr
    rintro ⟨w0,r0,d0,rr,qq,_,_⟩
    cases rr <;> simp
  have bit := tagged.then_ (takeBit (fun s : State=>s.rest.headD false) (fun s=>s.rest.tail))
  have tail_ := tagged.then_ (dropOne (fun s : State=>s.rest.headD false) (fun s=>s.rest.tail))
  have request : Prints src (fun s=>s.tick.request) :=
    w.both ((bit.append r).both d)
  have out := request.then_ (prints_tick.reindex State.tick)
  have rem_ : Prints src (fun s=>encode s.w (s.rem : Word s.w)) := by
    have p : Prints src (fun s=>encode s.w (s.rem : Word s.w) ++ [false]) :=
      out.second.congr widen_rem
    exact ((w.both p).then_ (splitAt_ (fun s : State=>encode s.w (s.rem : Word s.w))
      (fun _=>[false]) (fun s=>tally s.w) (fun s=>by simp [tally,encode_length]))).first
  have new_ := w.both (d.both (rem_.both (tail_.both (out.first.append q))))
  have exact_ : Prints src (fun s=>s.next.file) := by
    apply (rest.ifEmpty raw new_).congr
    rintro ⟨w0,r0,d0,rr,qq,_,_⟩
    cases rr <;> rfl
  have stop : Prints src (fun s=>[s.rest.isEmpty]) := by
    apply (rest.ifEmpty (constant src [true]) (constant src [false])).congr
    rintro ⟨w0,r0,d0,rr,qq,_,_⟩
    cases rr <;> rfl
  exact (stop.append exact_).computes

def advance (s : State) : Nat → State
  | 0 => s
  | i+1 => (advance s i).next

theorem frame_sizes (s : State) :
    s.file.length = 6*s.w+6+2*s.rest.length+s.q.length := by
  change (SharpUpper.Canonical.pair (tally s.w) (SharpUpper.Canonical.pair (encode (s.w+1) s.d)
    (SharpUpper.Canonical.pair (encode s.w s.r) (SharpUpper.Canonical.pair s.rest s.q)))).length = _
  simp only [SharpUpper.Canonical.pair_length,tally,List.length_replicate,encode_length]
  omega

theorem trajectory (s : State) (j : Nat) :
    (advance s j).w=s.w ∧
    (advance s j).rest=s.rest.drop j ∧
    (advance s j).rest.length+(advance s j).q.length=s.rest.length+s.q.length := by
  induction j with
  | zero => simp [advance]
  | succ j ih =>
    obtain ⟨hw,hr,hl⟩ := ih
    have dr : s.rest.drop (j+1) = (s.rest.drop j).tail := by
      rw [← List.drop_drop]; simp
    cases e : (advance s j).rest with
    | nil =>
      rw [←hr,e] at dr
      simpa [advance,State.next,e,dr] using And.intro hw hl
    | cons b bs =>
      rw [←hr,e] at dr
      simp [advance,State.next,e,dr,hw] at hl ⊢
      omega

theorem loop_computes :
    Computes State.file (fun s=>(advance s (s.rest.length+1)).file) := by
  apply computes_trajectory (fun s : State=>s.rest.length+1) (fun s j=>(advance s j).file)
    (fun _=>Nat.zero_lt_succ _) (B:=1) (e:=1)
  · intro s
    rw [advance,frame_sizes]
    simp
    omega
  · intro s j _
    rw [advance,frame_sizes,frame_sizes]
    obtain ⟨hw,hr,hl⟩ := trajectory s j
    rw [hw]
    have le_ : (advance s j).rest.length ≤ s.rest.length := by simp [hr]
    simp
    omega
  · apply (step.reindex (fun s : Σ s : State, Fin (s.rest.length+1)=>advance s.1 s.2.val)).congr
    intro s
    have eq : (advance s.1 s.2.val).rest.isEmpty = decide (s.2.val+1=s.1.rest.length+1) := by
      rw [(trajectory _ _).2.1]
      have l := s.2.isLt
      cases h : s.1.rest.drop s.2.val with
      | nil =>
        have z := congrArg List.length h
        simp [List.length_drop] at z
        simp [show s.2.val=s.1.rest.length by omega]
      | cons a t =>
        have z := congrArg List.length h
        simp [List.length_drop] at z
        simp [show s.2.val≠s.1.rest.length by omega]
    change ((advance s.1 s.2.val).rest.isEmpty :: _) = _
    rw [eq]
    rfl

#print axioms step
#print axioms loop_computes
end SharpETH.GeneralSender.DivLoop
