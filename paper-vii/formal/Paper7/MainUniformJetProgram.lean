import Paper7.MainUniformJetLegal
import Paper7.MainUniformJetValues

/-! Compile an entire postorder term with an arbitrary placement offset.
The recursion preserves every earlier register and recovers every requested
coefficient of its actual polynomial in every rational algebra. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag Polynomial
open scoped Polynomial

def stream (W:ℕ):ℕ→List (Token J)→List Row
  | _,[]=>[]
  | s,t::ts=>rows W s t++stream W (s+1) ts

theorem stream_length (W s:ℕ) (ts:List (Token J)):(stream W s ts).length=ts.length*stride J:=by
  induction ts generalizing s with
  | nil=>simp [stream]
  | cons h ts ih=>simp only [stream,List.length_append,rows_len,ih,List.length_cons,Nat.succ_mul];omega

theorem stream_append (W s:ℕ) (ts us:List (Token J)):
    stream W s (ts++us)=stream W s ts++stream W (s+ts.length) us:=by
  induction ts generalizing s with
  | nil=>simp [stream]
  | cons h ts ih=>simp only [List.cons_append,stream,ih,List.append_assoc,List.length_cons,Nat.add_succ,Nat.succ_add]

def program (W s:ℕ) (a:Term J):List Row:=stream W s a.tokens

theorem program_length (W s:ℕ) (a:Term J):(program W s a).length=a.count*stride J:=stream_length ..
theorem next_start (W s:ℕ) (a:Term J):base J s+(program W s a).length=base J (s+a.count):=by
  rw [program_length];exact (Nat.add_mul ..).symm

theorem binary_count (b:Bool) (l r:Term J):(.binary b l r:Term J).count=l.count+r.count+1:=by
  simp only [Term.count,Term.tokens,List.length_append,List.length_singleton]

theorem binary_program (W s:ℕ) (b:Bool) (l r:Term J):
    program W s (.binary b l r)=program W s l++(program W (s+l.count) r++rows W (s+l.count+r.count) (Token.op (J:=J) b r.count)):=by
  simp only [program,Term.tokens,stream_append,stream,List.append_nil,List.append_assoc,Term.count,Nat.add_assoc]

def valid (B W m:ℕ):Term J→Prop
  | .atom v=>∀j,LeafOK B W m (v j)
  | .binary _ l r=>valid B W m l ∧ valid B W m r

theorem topology (B W m s:ℕ) (a:Term J) (ok:valid B W m a) (width:2≤W) (room:base J (s+a.count)≤2^B):
    Checked B W m (base J s) (program W s a):=by
  induction a generalizing s with
  | atom v=>
    simpa only [program,Term.tokens,stream,List.append_nil] using checked B W m s (.leaf v) ok width room
  | binary b l r hl hr=>
    have positive:=l.positive
    have total:=r.positive
    rw [binary_count] at room
    have monotone {i j:ℕ} (h:i≤j):base J i≤base J j:=Nat.mul_le_mul_right _ h
    rw [binary_program];apply (hl s ok.1 ((monotone (by omega)).trans room)).append
    rw [next_start];apply (hr (s+l.count) ok.2 ((monotone (by omega)).trans room)).append
    rw [next_start]
    exact checked B W m (s+l.count+r.count) (.op b r.count) ⟨total,by omega⟩ width ((monotone (by omega)).trans room)

theorem execute {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A) (s:ℕ) (a:Term J) (k:Fin J):
    run W x (base J s) (program W s a) bank (reg J (s+a.count-1) k.val)=(meaning W x a).coeff k.val:=by
  induction a generalizing s bank k with
  | atom v=>
    have pos:s+(Term.atom v).count-1=s:=by simp [Term.count,Term.tokens]
    rw [pos];change run W x (base J s) (rows W s (.leaf v)++[]) bank (reg J s k.val)=_
    rw [List.append_nil,computed W s (.leaf v) trivial,leaf_value];rfl
  | binary b l r left right=>
    let mid:=s+l.count;let stop:=mid+r.count
    let lb:=run W x (base J s) (program W s l) bank
    let rb:=run W x (base J mid) (program W mid r) lb
    have lpos:=l.positive;have rpos:=r.positive
    have final_:s+(Term.binary b l r).count-1=stop:=by rw [binary_count];dsimp [stop,mid];omega
    rw [binary_program,final_,run_append,next_start,run_append,next_start]
    change run W x (base J stop) (rows W stop (Token.op (J:=J) b r.count)) rb (reg J stop k.val)=_
    have ready:Ready stop (Token.op (J:=J) b r.count):=⟨rpos,by dsimp [stop,mid];omega⟩
    rw [computed W stop _ ready]
    have left_ (j:Fin J):rb (reg J (stop-(r.count+1)) j.val)=(meaning W x l).coeff j.val:=by
      have name:stop-(r.count+1)=mid-1:=by dsimp [stop,mid];omega
      have lt_:mid-1 < mid:=by dsimp [mid];omega
      rw [name];exact (earlier W x lb (base J mid) (program W mid r) _ (reg_below lt_ j.isLt)).trans (left bank s j)
    have right_ (j:Fin J):rb (reg J (stop-1) j.val)=(meaning W x r).coeff j.val:=right lb mid j
    cases b with
    | false=>rw [add_value,left_,right_];exact (coeff_add ..).symm
    | true=>exact multiply_value W stop r.count x rb _ _ left_ right_ k
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.topology
#print axioms Paper7.MainUniform.JetCompilation.execute
