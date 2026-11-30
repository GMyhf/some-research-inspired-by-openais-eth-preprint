import SharpFlowerCompactReverse

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure CurrentCodec (k : ℕ) where
  vars : ℕ
  M : ℕ
  fuel : ℕ
  bitmap : Word
  exact : bitmap.length=(2*vars+1)^k
  /-- The rest of the outer queue, retained byte-for-byte, never decoded. -/
  tail_ : Word

namespace CurrentCodec
variable {k : ℕ}

def header (x : CurrentCodec k) : Word := pair (tally x.vars) (tally x.M)
def frame (x : CurrentCodec k) : Word := pair (tally x.fuel) x.bitmap
def input (x : CurrentCodec k) : Word := pair x.header (pair x.frame x.tail_)
def request (x : CurrentCodec k) : ReverseBitmap k := ⟨2*x.vars,x.bitmap,x.exact⟩
def compactFrame (x : CurrentCodec k) : Word := pair (tally x.fuel) x.request.output

/-- False denotes genuine fuel-zero bypass; true denotes compact row
ingress ready for a later classifier. Neither tag claims a branch. -/
def prepared (x : CurrentCodec k) : Word :=
  if x.fuel=0 then pair [false] x.input
  else pair [true] (pair x.header (pair x.compactFrame x.tail_))

theorem request_printer (k : ℕ) :
    Prints (input (k:=k)) (fun x=>x.request.compact) := by
  have gate : Prints (input (k:=k)) header := fst_ _ _
  have raw : Prints (input (k:=k)) (fun x=>pair x.frame x.tail_) := snd_ _ _
  let src := input (k:=k)
  have twice : Prints src (fun x=>tally (2*x.vars)) := by
    apply (Files.term src (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
      (fun _=>gate.first) ((Term.var 0).plus (.var 0))).congr
    intro x
    simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]
  exact twice.both raw.first.second

theorem reply_printer (k : ℕ) :
    Prints (fun x : CurrentCodec k=>pair x.request.output x.input)
      (fun x=>pair [true] (pair x.header (pair x.compactFrame x.tail_))) := by
  let s := fun x : CurrentCodec k=>pair x.request.output x.input
  have out : Prints s (fun x=>x.request.output) := fst_ _ _
  have save : Prints s input := snd_ _ _
  have f : Prints s frame := save.second.first
  exact (constant s [true]).both (save.first.both ((f.first.both out).both save.second.second))

private theorem isZero (k : ℕ) :
    Prints (input (k:=k)) (fun x=>decide (x.fuel=0)::x.input) := by
  let s:=input (k:=k)
  have raw : Prints s (fun x=>pair x.frame x.tail_) := snd_ _ _
  have bit : Prints s (fun x=>[decide (x.fuel=0)]) := by
    apply (raw.first.first.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    by_cases h:x.fuel=0 <;> simp [tally,h]
  exact bit.append (copy s)

/-- Current-record ABI ingress over explicit bitmap frames. The ordinary
machine takes the actual fuel-zero branch before decoding. In every
positive case it performs exact compact reverse conversion, preserves
the header and queue tail and retains fuel unmodified. -/
theorem actual_ingress (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b J j : ℕ, ∃ T W : CurrentCodec k→ℕ,
      (∀ x : CurrentCodec k, x.fuel=0 → T x≤J*(x.input.length+1)^j ∧ W x=T x) ∧
      ∀ x : CurrentCodec k,
        let P := A*(x.input.length+1)^a
        let Q := B*(x.input.length+1)^b
        ∃ u≤P+1+Q+T x, Z.takes x.input x.prepared u (max P (Q+W x)) := by
  obtain ⟨D,d,dates,room,e⟩ := ReverseBitmap.actual_compact k
  obtain ⟨L,l,C,c,live⟩ := callback (request_printer k) (reply_printer k) D d
  obtain ⟨E,o,J,j,zero_⟩ := ((constant (input (k:=k)) [false]).both (copy input)).returns
  let left : Routine := ⟨L,l⟩
  let right : Routine := ⟨E,o⟩
  have one (x : CurrentCodec k) :
      ∃ t W, (if decide (x.fuel=0) then right else left).takes x.input x.prepared t W ∧
        (x.fuel=0 → t≤J*(x.input.length+1)^j ∧ W=t) := by
    by_cases h : x.fuel=0
    · rw [if_pos (decide_eq_true h)]
      obtain ⟨t,ht,ret⟩ := zero_ x
      exact ⟨t,t,by simpa [h,right,Routine.takes,prepared] using ret,fun _=>⟨ht,rfl⟩⟩
    · rw [if_neg (fun p=>h (of_decide_eq_true p))]
      obtain ⟨t,_,s⟩ := e x.request
      obtain ⟨u,_,ret⟩ := live x t _ s
      exact ⟨u,_,by simpa [h,left,Routine.takes,prepared] using ret,fun hi=>(h hi).elim⟩
  choose T W ret using one
  obtain ⟨R,B,b,r⟩ := marked left right
  obtain ⟨Z,p,A,a,tag⟩ := forward (isZero k) R.device R.out
  refine ⟨⟨Z,p⟩,A,a,B,b,J,j,T,W,fun x=>(ret x).2,?_⟩
  intro x
  obtain ⟨u,hu,ans⟩ := r (decide (x.fuel=0)) x.input x.prepared (T x) (W x) (ret x).1
  obtain ⟨v,hv,done_⟩ := tag x (Fields.word x.prepared) u _ ans
  exact ⟨v,by omega,done_⟩
end CurrentCodec

#print axioms CurrentCodec.actual_ingress
end ETHSharpOuter.SparseDfs.Flower


