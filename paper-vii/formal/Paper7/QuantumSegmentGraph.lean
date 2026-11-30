import Paper7.QuantumPortValues

/-! The source graph actually emitted from an arbitrary chronological
gate list. Each two-wire gate owns four named Boolean edges and each
finished wire segment contributes its one- or two-port numerator. -/
noncomputable section
namespace Paper7.QuantumNetwork
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit
inductive End where | boundary (b:Bool) | port (i:ℕ) deriving DecidableEq
def End.read (e:End) (s:ℕ→Bool):Bool:=match e with | .boundary b=>b | .port i=>s i
structure Form (n:ℕ) where
  start:Fin n→End
  mat:Fin n→Matrix2 Word
def start (x:Basis n):Form n:=⟨fun i=>.boundary (x i),fun _=>ident⟩
def push (F:Form n) (i:Fin n) (g:Single):Form n:=⟨F.start,Function.update F.mat i (comp (single g) (F.mat i))⟩
def leftIn (r:ℕ):=4*r
def rightIn (r:ℕ):=4*r+1
def leftOut (r:ℕ):=4*r+2
def rightOut (r:ℕ):=4*r+3
def reset (F:Form n) (r:ℕ) (i j:Fin n):Form n:=⟨set2 F.start i j (.port (leftOut r)) (.port (rightOut r)),set2 F.mat i j ident ident⟩
def instantiate (F:Form n) (s:ℕ→Bool):Front n:=⟨fun i=>(F.start i).read s,F.mat⟩
def token (r:ℕ) (s:ℕ→Bool):Token:=((s (leftIn r),s (rightIn r)),(s (leftOut r),s (rightOut r)))
def inputs:(gs:List (Gate n))→ℕ→(ℕ→Bool)→Ports (stages gs)
  | [],_,_=>PUnit.unit
  | .single _ _::gs,r,s=>inputs gs r s
  | .double .. ::gs,r,s=>(token r s,inputs gs (r+1) s)
inductive Tensor where
  | segment (x y:End) (m:Matrix2 Word)
  | gate (r:ℕ) (g:Double)
def tensor (f:Tensor) (s:ℕ→Bool):Word:=match f with
  | .segment x y m=>m (y.read s) (x.read s)
  | .gate r g=>pair g (token r s).2 (token r s).1
def finished (F:Form n) (y:Basis n):List Tensor:=List.ofFn (fun i=>.segment (F.start i) (.boundary (y i)) (F.mat i))
def compile:(gs:List (Gate n))→ℕ→Form n→Basis n→List Tensor
  | [],_,F,y=>finished F y
  | .single i g::gs,r,F,y=>compile gs r (push F i g) y
  | .double i j _ g::gs,r,F,y=>
    .segment (F.start i) (.port (leftIn r)) (F.mat i) :: .segment (F.start j) (.port (rightIn r)) (F.mat j) ::
    .gate r g :: compile gs (r+1) (reset F r i j) y
def score (xs:List Tensor) (s:ℕ→Bool):ℂ:=(xs.map (fun t=>value (tensor t s))).prod
theorem reset_ (F:Form n) (r:ℕ) (i j:Fin n) (s:ℕ→Bool):instantiate (reset F r i j) s=idle (instantiate F s) i j (token r s).2:=by
  unfold instantiate reset idle;congr 1;funext k
  simp only [patch,set2,Function.update_apply,token];split_ifs <;>rfl
theorem same (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (s:ℕ→Bool):
    score (compile gs r F y) s=value (fixed gs (instantiate F s) y (inputs gs r s)):=by
  induction gs generalizing r F with
  | nil=>rw [compile,score,finished,List.map_ofFn,List.prod_ofFn,inputs,fixed,final_];rfl
  | cons g gs ih=>
    cases g with
    | single i g=>exact ih r (push F i g)
    | double i j ne g=>
      change value (F.mat i (s (leftIn r)) ((F.start i).read s))*(value (F.mat j (s (rightIn r)) ((F.start j).read s))*
        (value (pair g (token r s).2 (token r s).1)*score (compile gs (r+1) (reset F r i j) y) s))=_
      rw [ih,reset_,inputs,fixed,value_mul,local_value];unfold branch bilocal instantiate token;ring
#print axioms same
end Paper7.QuantumNetwork
end
