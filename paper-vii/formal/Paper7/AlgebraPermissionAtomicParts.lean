import Paper7.AlgebraPermissionAtomicDigitCode

/-! Ordered sparse support lists generate separate finite-word programs for the
weighted high-bit deficit and the product of the exposed Boolean literals. -/
namespace Paper7.AtomicParts
open FinitePrecision AtomicProgram AtomicHistory AtomicSpan AtomicCode AtomicDigitCode
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c:ℕ}
def absent (A c:ℕ) (b:Bit w) (x:Cube w):ℕ:=if b∈x then 0 else weight (idx b) A c
def exposed (A c:ℕ) (b:Bit w) (x:Cube w):ℕ:=if A+max 1 c≤ idx b then 1 else (flag {b} x).toNat
def holes (A c:ℕ) (s:List (Bit w)) (x:Cube w):ℕ:=(s.map (fun b=>absent A c b x)).sum
def lowProduct (A c:ℕ) (s:List (Bit w)) (x:Cube w):ℕ:=(s.map (fun b=>exposed A c b x)).prod

structure Parts (w:I→ℕ) (c:ℕ) (L:List ℕ) (p:ℕ) where
  missing:Code w c L p
  low:Code w c L p

def compile (c:ℕ) (L:List ℕ) (p:ℕ) (hp:0<p):List (Bit w)→Parts w c L p
  | []=>⟨.lit L p hp 0,.lit L p hp 1⟩
  | b::s=>
    let prev:=compile c L p hp s
    if high:L.sum+max 1 c≤ idx b then
      let diff:=Code.bin .sub (.lit L p hp (2^(idx b-L.sum))) (weighted b L p hp)
      ⟨.bin .add diff prev.missing,prev.low⟩
    else
      ⟨prev.missing,.bin .mul (literal b L p hp (Nat.lt_of_not_ge high)) prev.low⟩

structure Checked (s:List (Bit w)) (c:ℕ) (L:List ℕ) (p W:ℕ) (code:Parts w c L p):Prop where
  dOk:code.missing.safe
  lOk:code.low.safe
  dEval:∀x,code.missing.eval x=((holes L.sum c s x:ℕ):Word p)
  lEval:∀x,code.low.eval x=((lowProduct L.sum c s x:ℕ):Word p)
  dNodes:code.missing.nodes≤s.length*(L.length+12)+1
  lNodes:code.low.nodes≤s.length*(L.length+12)+1
  dPeak:code.missing.peak≤p+W
  lPeak:code.low.peak≤p+W

theorem trace (s:List (Bit w)) (c:ℕ) (L:List ℕ) (p W:ℕ) (hp:0<p) (bound:∀b∈s,w b.1≤W):
    Checked s c L p W (compile c L p hp s):=by
  induction s with
  | nil=>
    constructor <;> simp [compile,Code.safe,Code.eval,Code.nodes,Code.peak,holes,lowProduct]
  | cons b s ih=>
    let prev:=compile c L p hp s
    have old:Checked s c L p W prev:=ih (fun b hb=>bound b (by simp [hb]))
    have owner:w b.1≤W:=bound b (by simp)
    have native_:idx b<w b.1:=b.2.isLt
    have count_:(b::s).length*(L.length+12)+1=s.length*(L.length+12)+1+(L.length+12):=by simp [Nat.succ_mul];omega
    by_cases high:L.sum+max 1 c≤ idx b
    · rw [compile,dif_pos high]
      obtain ⟨safe_,eval_,cost,width⟩:=weighted_trace (c:=c) b L p hp
      refine ⟨⟨⟨trivial,safe_⟩,old.dOk⟩,old.lOk,?_,?_,?_,?_,?_,?_⟩
      · intro x
        change (((2^(idx b-L.sum):ℕ):Word p)-(weighted (c:=c) b L p hp).eval x)+prev.missing.eval x=_
        rw [eval_,old.dEval]
        by_cases mem:b∈x <;> simp [holes,absent,weight,high,flag,mem]
      · intro x
        simpa only [lowProduct,List.map_cons,List.prod_cons,exposed,if_pos high,one_mul] using old.lEval x
      · rw [count_];change 1+(weighted (c:=c) b L p hp).nodes+1+prev.missing.nodes+1≤_
        have n:=old.dNodes;omega
      · rw [count_];exact old.lNodes.trans (Nat.le_add_right ..)
      · change max p (max (max p (max p (weighted (c:=c) b L p hp).peak)) prev.missing.peak)≤_
        have n:=old.dPeak;omega
      · exact old.lPeak
    · rw [compile,dif_neg high]
      let lo:=Nat.lt_of_not_ge high
      obtain ⟨safe_,eval_,cost,width⟩:=literal_trace b L p hp lo
      refine ⟨old.dOk,⟨safe_,old.lOk⟩,?_,?_,?_,?_,?_,?_⟩
      · intro x
        simpa only [holes,List.map_cons,List.sum_cons,absent,weight,if_neg high,ite_self,zero_add] using old.dEval x
      · intro x
        change (literal b L p hp lo).eval x*prev.low.eval x=_
        rw [eval_,old.lEval]
        simp only [lowProduct,List.map_cons,List.prod_cons,exposed,if_neg high,Nat.cast_mul]
      · rw [count_];exact old.dNodes.trans (Nat.le_add_right ..)
      · rw [count_];change (literal b L p hp lo).nodes+prev.low.nodes+1≤_
        have n:=old.lNodes;omega
      · exact old.dPeak
      · change max p (max (literal b L p hp lo).peak prev.low.peak)≤_
        have n:=old.lPeak;omega

#print axioms trace
end Paper7.AtomicParts
