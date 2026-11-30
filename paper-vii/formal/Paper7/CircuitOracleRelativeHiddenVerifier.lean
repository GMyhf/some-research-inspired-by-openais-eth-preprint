import Paper7.CircuitOracleRelativeHiddenSession
import Paper7.CircuitLanguageExplicitCounts

/-! On a genuine paired input the guarded query accepts precisely
the original width-n witness and forces its standard-width extension
to be zero everywhere beyond the claimed row. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity.Hidden
open Preparation Counter ReductionLanguages
variable {W : ℕ}

theorem prefix_ofFn (v : Fin W→Bool) (r : ℕ) (fit : r≤W):
    (List.ofFn v).take r=List.ofFn (fun i : Fin r=>v (Fin.castLE fit i)):=by
  apply List.ext_getElem
  · simp [Nat.min_eq_left fit]
  · intro i h g;simp only [List.getElem_take,List.getElem_ofFn];rfl

theorem suffix_zero (v : Fin W→Bool) (r : ℕ):((List.ofFn v).drop r).count true=0 ↔
    ∀j : Fin W,r≤j.val→v j=false:=by
  rw [List.count_eq_zero]
  constructor
  · intro all_ j enough
    cases val:v j with
    | false=>rfl
    | true=>
      exfalso;apply all_;apply List.mem_iff_getElem.mpr
      have bound:j.val-r<((List.ofFn v).drop r).length:=by simp;omega
      exact ⟨j.val-r,bound,by simpa only [List.getElem_drop,List.getElem_ofFn,Nat.add_sub_of_le enough] using val⟩
  · rintro all_ yes
    obtain ⟨i,hi,eq⟩:=List.mem_iff_getElem.mp yes
    have bound:r+i<W:=by simp at hi;omega
    have no:=all_ ⟨r+i,bound⟩ (show r≤r+i by omega)
    simp only [List.getElem_drop,List.getElem_ofFn] at eq
    rw [no] at eq;contradiction

theorem paired (k : ℕ) (A : Word→Bool) (x : Input) (v : Fin W→Bool) (fit : Fields.root k x.1≤W):
    Accept A (verifier k) (pair x v) ↔
    (∀j : Fin W,Fields.root k x.1≤j.val→v j=false) ∧
    A (raw (Fields.bits x) (List.ofFn (fun i=>v (Fin.castLE fit i))))=true:=by
  let q:=Fields.bits x
  let r:=Fields.root k x.1
  let vs:=List.ofFn v
  let w:=vs.take r
  let rem:=vs.drop r
  let z:=Tagged.pairWord q vs
  let a:=List.replicate (z.length+1) false
  let b:=List.replicate ((Normalizer.norm z).length+1) false
  let tail:=rem++(a++b)
  have len:q.length=x.1:=List.length_ofFn
  have width:w.length=Fields.root k q.length:=by simp [w,vs,len,r,Nat.min_eq_left fit]
  have rejoin:w++rem=vs:=List.take_append_drop ..
  have shape:normal (normal (pair x v))=src q (w++tail):=by
    change Fields.word (Normalizer.norm (Fields.bits (Fields.word (Normalizer.norm (Fields.bits (pair x v))))))=_
    rw [Fields.bits_word,ShortWitness.original_pair]
    change Fields.word (Normalizer.norm (Normalizer.norm z))=_
    rw [show Normalizer.norm z=Tagged.pairWord q (vs++a) from Normalizer.pair q vs,Normalizer.pair]
    have size:(Tagged.pairWord q (vs++a)).length=(Normalizer.norm z).length:=(congrArg List.length (Normalizer.pair q vs)).symm
    rw [size]
    change Fields.word (Tagged.pairWord q ((vs++a)++b))=_
    rw [←rejoin]
    simp only [Tagged.pairWord,src,lead,tail,List.append_assoc]
  obtain ⟨t,_,stop,answer⟩:=session k A (pair x v) q w tail shape width
  have count:tail.count true=rem.count true:=by simp [tail,a,b,List.count_replicate]
  rw [count] at answer
  rw [←observed _ t stop,answer,Bool.and_eq_true,decide_eq_true_eq,suffix_zero]
  rw [show w=List.ofFn (fun i : Fin r=>v (Fin.castLE fit i)) from prefix_ofFn v r fit]

theorem fixed (k : ℕ) (A : Word→Bool):∃C d,Halts A (verifier k) (fun n=>C*(n+1)^d):=by
  obtain ⟨C,d,bound⟩:=polynomial k
  refine ⟨C,d,?_⟩
  intro s
  obtain ⟨q,w,tail,shape,wide,fits,rest⟩:=typed k s
  obtain ⟨t,ht,stop,_⟩:=session k A s q w tail shape wide
  exact ⟨t,ht.trans (bound _ _ _ fits rest),stop⟩

def equivalence (k : ℕ) (A : Word→Bool) (x : Input) {W : ℕ} (fit : Fields.root k x.1≤W):
    {y : Fin (Fields.root k x.1)→Bool // A (raw (Fields.bits x) (List.ofFn y))=true} ≃
      {v : Fin W→Bool // Accept A (verifier k) (pair x v)} where
  toFun y:=⟨ExplicitFile.padded y.val,(paired k A x _ fit).mpr ⟨fun j high=>dif_neg (by omega),by
    rw [ExplicitFile.exact_prefix];exact y.property⟩⟩
  invFun y:=⟨fun j=>y.val (Fin.castLE fit j),((paired k A x _ fit).mp y.property).2⟩
  left_inv y:=Subtype.ext (ExplicitFile.exact_prefix fit y.val)
  right_inv y:=by
    apply Subtype.ext;funext j
    by_cases low:j.val<Fields.root k x.1
    · exact dif_pos low
    · exact (dif_neg low).trans (((paired k A x _ fit).mp y.property).1 j (by omega)).symm

end Paper7.CircuitLanguages.Relativized.Complexity.Hidden
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.equivalence


