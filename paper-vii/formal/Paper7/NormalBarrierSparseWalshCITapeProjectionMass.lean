import Paper7.NormalBarrierSparseWalshCITapeModelProjection

/-! Summing the actual transactions at one seed, mask and bin gives the
negative measurement of the stored sparse model, even for repeated
frequencies and zero coefficients. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.ModelProjection
open QuadraticVerifier QuotientRecovery TraceSlices WalshTape Storage Condenser TapeSeed MomentRows
open NativeDfsControl NativeDfsControl.Files NativeBinary
open scoped Classical BigOperators

abbrev Entries (p:Origin):=List (X p.v×ℤ)
def term {p:Origin} (tag:Word) (e:X p.v×ℤ):Term:=⟨p,tag,e.1,e.2⟩
def read {p:Origin} (xs:Entries p) (i:X p.v):=KeyedSums.sum_ i xs
def census {p:Origin} {t:ℕ} (x:X p.v→ℤ) (a:Loc p t):=
  Decoding.observed (fun i j=>maps (p.lib t) i j) x a.1 (flagAt a.2.1) (numbered (p.B t) a.2.2)
def moves {p:Origin} (t:ℕ) (e:X p.v×ℤ):List (Loc p t×ℤ):=
  (List.ofFn (fun s:Fin (seeds p t)=>List.ofFn (fun f:Fin (masks p)=>
    (loc (⟨term [] e,s⟩:Spot t) f,debit (term [] e) f)))).flatten
def locCode (p:Origin) (t:ℕ):KeyedSums.Code (Loc p t):=
  ⟨locKey,keyWidth p t,fun i=>key_size p t i.1.val i.2.1.val i.2.2.val,loc_injective p t⟩
theorem sum_append {I:Type} [DecidableEq I] (i:I) (a b:List (I×ℤ)):
    KeyedSums.sum_ i (a++b)=KeyedSums.sum_ i a+KeyedSums.sum_ i b:=by simp only [KeyedSums.sum_,List.map_append,List.sum_append]
theorem matched {p:Origin} (f:Fin (masks p)) (x:X p.v) (z:ℤ):
    debit (term (p:=p) [] (x,z)) f= -Decoding.select (flagAt f) (fun _=>z) x := by
  refine Fin.cases ?_ (fun i=>?_) f
  · rfl
  · by_cases zero:x i=0 <;>simp [debit,term,flagAt,Decoding.select,testBit,zero]
theorem key_eq {p:Origin} {t:ℕ} (e:X p.v×ℤ) (s:Fin (seeds p t)) (f:Fin (masks p)) (a:Loc p t):
    loc (⟨term [] e,s⟩:Spot t) f=a↔s=a.1 ∧ f=a.2.1 ∧ maps (p.lib t) s e.1=numbered _ a.2.2 := by
  rcases a with ⟨j,g,b⟩
  change (s,f,(numbered _).symm (maps (p.lib t) s e.1))=(j,g,b)↔_
  simp only [Prod.mk.injEq,Equiv.symm_apply_eq];rfl

theorem one {p:Origin} (t:ℕ) (e:X p.v×ℤ) (a:Loc p t):
    KeyedSums.sum_ a (moves t e)=
    if maps (p.lib t) a.1 e.1=numbered _ a.2.2 then -Decoding.select (flagAt a.2.1) (fun _=>e.2) e.1 else 0 := by
  let h:=fun s:Fin (seeds p t)=>maps (p.lib t) s e.1=numbered _ a.2.2
  have item (s:Fin (seeds p t)) (f:Fin (masks p)):
      (if loc (⟨term [] e,s⟩:Spot t) f=a then debit (term [] e) f else 0)=
      (if s=a.1 then (if f=a.2.1 then (if h s then debit (term [] e) f else 0) else 0) else 0):=by
    calc
      _=(if s=a.1 ∧ f=a.2.1 ∧ h s then debit (term [] e) f else 0):=if_congr (key_eq (p:=p) (t:=t) e s f a) rfl rfl
      _=_:=by by_cases se:s=a.1 <;>by_cases fe:f=a.2.1 <;>simp [se,fe]
  simp only [KeyedSums.sum_,moves,List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,item]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [matched]

def pulse {w:ℕ} (x:X w) (z:ℤ) (i:X w):=if x=i then z else 0
theorem select_pulse (f:Option (Fin w)) (x i:X w) (z:ℤ):
    Decoding.select f (pulse x z) i=(if x=i then Decoding.select f (fun _=>z) x else 0) := by
  by_cases eq_:x=i
  · subst i;cases f with
    | none=>simp [Decoding.select,pulse]
    | some j=>simp [Decoding.select,testBit,pulse]
  · cases f with
    | none=>simp [Decoding.select,pulse,eq_]
    | some j=>simp [Decoding.select,testBit,pulse,eq_]
theorem observed_delta {D U:Type} (H:D→X w→U) (tid:D) (f:Option (Fin w)) (j:U) (x:X w) (z:ℤ):
    Decoding.observed H (pulse x z) tid f j=(if H tid x=j then Decoding.select f (fun _=>z) x else 0) := by
  classical
  let v:=Decoding.select f (fun _=>z) x
  have at_ (i:X w):(if H tid i=j then Decoding.select f (pulse x z) i else 0)=
      (if i=x then (if H tid x=j then v else 0) else 0):=by
    rw [select_pulse];by_cases same:i=x
    · subst i;simp [v]
    · simp [same,Ne.symm same]
  change (∑i,if H tid i=j then Decoding.select f (pulse x z) i else 0)=_
  simp only [at_,Finset.sum_ite_eq',Finset.mem_univ,if_true];rfl
theorem delta {p:Origin} {t:ℕ} (a:Loc p t) (x:X p.v) (z:ℤ):
    census (pulse x z) a=(if maps (p.lib t) a.1 x=numbered (p.B t) a.2.2 then Decoding.select (flagAt a.2.1) (fun _=>z) x else 0) :=
  by
    unfold census
    have h:=observed_delta (fun i c=>maps (p.lib t) i c) a.1 (flagAt a.2.1) (numbered (p.B t) a.2.2) x z
    by_cases e:maps (p.lib t) a.1 x=numbered (p.B t) a.2.2
    · simp only [if_pos e] at h ⊢;exact h
    · simp only [if_neg e] at h ⊢;exact h
theorem observed_add {D U:Type} (H:D→X w→U) (tid:D) (f:Option (Fin w)) (j:U) (y z:X w→ℤ):
    Decoding.observed H (fun i=>y i+z i) tid f j=Decoding.observed H y tid f j+Decoding.observed H z tid f j := by
  classical
  unfold Decoding.observed Decoding.binsum
  rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro i _
  by_cases hit:H tid i=j
  · simp only [if_pos hit];cases f with
    | none=>rfl
    | some j=>by_cases zero:i j=0 <;>simp [Decoding.select,testBit,zero]
  · simp [hit]
theorem add_measure {p:Origin} {t:ℕ} (a:Loc p t) (y z:X p.v→ℤ):
    census (fun i=>y i+z i) a=census y a+census z a :=
  observed_add (fun i c=>maps (p.lib t) i c) a.1 (flagAt a.2.1) (numbered (p.B t) a.2.2) y z
theorem balance {p:Origin} (t:ℕ) (a:Loc p t) (xs:Entries p):
    KeyedSums.sum_ a (xs.flatMap (moves t))= -census (read xs) a := by
  induction xs with
  | nil=>
    have zero:read (p:=p) []=fun _=>0:=rfl
    rw [show KeyedSums.sum_ a ([].flatMap (moves t))=0 from rfl,zero]
    have h:=add_measure a (fun _=>0) (fun _=>0);simp only [add_zero] at h;omega
  | cons z xs ih=>
    have funEq:read (p:=p) (z::xs)=fun i=>pulse z.1 z.2 i+read xs i:=funext (fun _=>rfl)
    rw [List.flatMap_cons,sum_append,ih,funEq,add_measure,delta,one];split <;>ring

end Paper7.NormalBarrier.SparseWalshCI.ModelProjection
#print axioms Paper7.NormalBarrier.SparseWalshCI.ModelProjection.balance

