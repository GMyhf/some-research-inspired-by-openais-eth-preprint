import Paper7.GlobalTaylorPrintedRun
import Mathlib.Data.Vector.Basic

/-! Stream the ordinary public wire instructions while caching each exact
origin fraction once. Each component is a header followed by the counted
postfix records. The array has no enumeration over corner assignments. -/
namespace Paper7.GlobalTaylor.Printed
open SharedCircuit CircuitRows ScalarBits NativeJetBinaryPower
open scoped Classical

def packets (d:ℕ):ℕ:=4*(d+1)+3
def header (d:ℕ):ℕ:=(packets d).size
def frame (d w:ℕ) (code:List Token):List Bool:=BitStream.low (header d) code.length []++file w code
def unframe (d w:ℕ) (bs:List Bool):List Token:=fetch w (bs.drop (header d)) (field bs 0 (header d))

theorem frame_decode {d w:ℕ} (code:List Token) (length:code.length≤packets d) (fit:∀t∈code,Fits w t):
    unframe d w (frame d w code)=code:=by
  let headBits:=BitStream.low (header d) code.length []
  have n:headBits.length=header d:=BitStream.low_length ..
  have val:field (headBits++file w code) 0 (header d)=code.length:=by
    rw [field,List.drop_zero,←n,List.take_left];exact padded_exact _ _ (length.trans_lt (Nat.lt_size_self _))
  change fetch w ((headBits++file w code).drop (header d)) (field (headBits++file w code) 0 (header d))=code
  rw [val,←n,List.drop_left,fetch_file _ _ fit]

def width (m s d B:ℕ):ℕ:=(m+1).size+(s+1).size+(d+1).size+B+2
theorem fits_width (m s d B:ℕ):
    let W:=width m s d B
    2^B<2^W ∧ m≤2^W ∧ s≤2^W ∧ d+1≤2^W:=by
  have p (a:ℕ) (h:a.size≤width m s d B):a≤2^width m s d B:=
    (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by decide) h)
  refine ⟨(Nat.pow_lt_pow_right (by decide:1<2)) (by unfold width;omega),?_,?_,?_⟩
  · exact (Nat.le_succ m).trans (p (m+1) (by unfold width;omega))
  · exact (Nat.le_succ s).trans (p (s+1) (by unfold width;omega))
  · exact p (d+1) (by unfold width;omega)

structure Output (d n:ℕ) where
  zero:List.Vector ℚ n
  blocks:List.Vector (Vector (List Bool) (d+1)) n
def emit {m:ℕ} (d B W:ℕ):{n:ℕ}→Program (Gate (Fin m)) n→Output d n
  | _,.empty=>⟨List.Vector.nil,List.Vector.nil⟩
  | _,.push p g=>
    let old:=emit d B W p
    let r:=reduced (2*B+2) (raw old.zero.get g)
    let block:=Vector.ofFn fun k=>frame d W (post (row d old.zero.get g k) [])
    ⟨old.zero.cons (mkRat r.1 r.2),old.blocks.cons block⟩

theorem zero_cache {m n:ℕ} (p:Program (Gate (Fin m)) n) (d B W:ℕ)
    (bound:∀q∈traceData p,small (2^B) q):(emit d B W p).zero.get=GlobalTaylor.run 0 p:=by
  induction p with
  | empty=>funext i;exact i.elim0
  | push p g ih=>
    have h:=ih (fun q h=>bound q (List.mem_append_right _ h))
    have new_:=raw_bounds (GlobalTaylor.run 0 p) g B (fun q h=>bound q (List.mem_append_left _ h))
    funext i;refine Fin.cases ?_ (fun j=>?_) i
    · simp only [emit,List.Vector.get_cons_zero,h,reduced_correct _ _ new_.1,Rat.mkRat_self,raw_value,GlobalTaylor.run,Fin.cases_zero]
    · simpa only [emit,List.Vector.get_cons_succ,GlobalTaylor.run,Fin.cases_succ] using congrFun h j

def upper (d W:ℕ):ℕ:=header d+packets d*(3+2*W)
theorem block_length {m n:ℕ} (d W:ℕ) (v:Fin n→ℚ) (g:Gate (Fin m) n) (k:Fin (d+1)):
    (frame d W (post (row d v g k) [])).length≤upper d W:=by
  have ops:=row_ops d v g k
  have size:(post (row d v g k) []).length≤packets d:=by rw [post_count];unfold packets;simp;omega
  simpa only [frame,List.length_append,BitStream.low_length,file_length,upper] using Nat.add_le_add_left (Nat.mul_le_mul_right (3+2*W) size) (header d)

def contents {d n:ℕ} (p:Output d n):List Bool:=p.blocks.val.flatMap fun a=>a.toList.flatten
theorem file_cost {m n:ℕ} (p:Program (Gate (Fin m)) n) (d B W:ℕ):(contents (emit d B W p)).length≤n*(d+1)*upper d W:=by
  have one (n:ℕ) (v:Fin n→ℚ) (g:Gate (Fin m) n):
      ((Vector.ofFn (fun k=>frame d W (post (row d v g k) []))).toList.flatten).length≤(d+1)*upper d W:=by
    rw [Vector.toList_ofFn,List.length_flatten]
    change ((List.ofFn _).map List.length).sum≤_
    rw [List.map_ofFn]
    rw [Fin.sum_ofFn];exact (Finset.sum_le_sum (fun k _=>block_length d W v g k)).trans_eq (by simp)
  induction p with
  | empty=>simp [emit,contents,List.Vector.nil]
  | @push n p g ih=>
    change (_++contents (emit d B W p)).length≤_
    rw [List.length_append]
    have h:=one n (emit d B W p).zero.get g
    exact (Nat.add_le_add h ih).trans_eq (by ring)

theorem printed_row {m n s:ℕ} (p:Program (Gate (Fin m)) n) (g:Gate (Fin m) n) (d B:ℕ) (within:n+1≤s) (good:legal 0 (p.push g))
    (bound:∀q∈traceData (p.push g),small (2^B) q) (x:Fin m→ℚ) (k:Fin (d+1)) (previous:Fin (d+1)→ℚ)
    (old:∀j:Fin (d+1),j.val<k.val→previous j=(Directional.series x (gateJet d (jet d p) g)).coeff j.val):
    let W:=width m s d B
    let block:=((emit d B W (p.push g)).blocks.get 0)[k.val]
    (unframe d W block).foldl (act (Sum.elim (state x (jet d p)) previous)) []=[(Directional.series x (gateJet d (jet d p) g)).coeff k.val]:=by
  let W:=width m s d B
  have origin:=zero_cache p d B W (fun q h=>bound q (List.mem_append_right _ h))
  have fit:=fits_width m s d B
  have safe_:=safe_row d (GlobalTaylor.run 0 p) g k (2^B) (Nat.two_pow_pos _) (fun q h=>bound q (List.mem_append_left _ h))
  have codefit:=post_fits W (2^B) fit.1 fit.2.1 ((by omega:n≤s).trans fit.2.2.1) fit.2.2.2 _ safe_ [] (by simp)
  have cnt:(post (row d (GlobalTaylor.run 0 p) g k) []).length≤packets d:=by
    have h:=row_ops d (GlobalTaylor.run 0 p) g k;rw [post_count];unfold packets;simp;omega
  change (unframe d W (((emit d B W (p.push g)).blocks.get 0)[k.val])).foldl _ _=_
  simp only [emit,List.Vector.get_cons_zero,Vector.getElem_ofFn,origin]
  rw [frame_decode _ cnt codefit,stack];change [_]=[_];rw [row_value p g good d x k previous old]

theorem logarithmic_slots {n d c:ℕ} (h:d≤(n+1).log2*c):2^d≤(n+1)^c:=by
  calc 2^d≤2^((n+1).log2*c):=Nat.pow_le_pow_right (by decide) h
       _≤(n+1)^c:=by rw [pow_mul];exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _

end Paper7.GlobalTaylor.Printed
#print axioms Paper7.GlobalTaylor.Printed.printed_row
#print axioms Paper7.GlobalTaylor.Printed.file_cost
