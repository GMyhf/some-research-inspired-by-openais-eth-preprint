import Paper7.QuantumTensorHeight

/-! Charge each one-wire gate to its actual unfinished segment. A
two-wire gate closes two counters and starts both at zero. The sum of
all exponents on emitted segment, gate, and isolated-wire entries is
exactly the number of input gates. -/
noncomputable section
namespace Paper7.QuantumBudget
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork
open scoped BigOperators Classical
abbrev Age (n:ℕ):=Fin n→ℕ
def bump (a:Age n) (i:Fin n):Age n:=Function.update a i (a i+1)
def clear (a:Age n) (i j:Fin n):Age n:=set2 a i j 0 0
def charged:(gs:List (Gate n))→ℕ→Form n→Basis n→Age n→List (Tensor×ℕ)
  | [],_,F,y,a=>List.ofFn (fun i=>(Tensor.segment (F.start i) (.boundary (y i)) (F.mat i),a i))
  | .single i g::gs,r,F,y,a=>charged gs r (QuantumNetwork.push F i g) y (bump a i)
  | .double i j _ g::gs,r,F,y,a=>
    (.segment (F.start i) (.port (leftIn r)) (F.mat i),a i)::(.segment (F.start j) (.port (rightIn r)) (F.mat j),a j)::
    (.gate r g,1)::charged gs (r+1) (reset F r i j) y (clear a i j)
theorem original (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (a:Age n):
    (charged gs r F y a).map Prod.fst=compile gs r F y:=by
  induction gs generalizing a F r with
  | nil=>simp [charged,compile,finished,List.map_ofFn,Function.comp_def]
  | cons g gs ih=>cases g <;>simp [charged,compile,ih]
theorem count_ (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (a:Age n):
    (charged gs r F y a).length=3*stages gs+n:=by
  induction gs generalizing a F r with
  | nil=>simp [charged,stages]
  | cons g gs ih=>cases g <;>simp only [charged,List.length_cons,stages,ih];omega
theorem sum_bump (a:Age n) (i:Fin n):(∑j,bump a i j)=(∑j,a j)+1:=by
  rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),←Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]
  have eq:(∑j∈Finset.univ.erase i,bump a i j)=∑j∈Finset.univ.erase i,a j:=by
    apply Finset.sum_congr rfl;intro j hj;exact Function.update_of_ne (Finset.mem_erase.mp hj).1 ..
  rw [eq];change Function.update a i (a i+1) i+_=a i+_+1;rw [Function.update_self];omega
theorem total (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (a:Age n):
    ((charged gs r F y a).map Prod.snd).sum=(∑i,a i)+gs.length:=by
  induction gs generalizing a F r with
  | nil=>simp [charged,List.map_ofFn,List.sum_ofFn]
  | cons g gs ih=>
    cases g with
    | single i g=>rw [charged,ih,sum_bump,List.length_cons];omega
    | double i j ne g=>
      have use_:=aggregate a i j ne 0 0
      simp only [charged,List.map_cons,List.sum_cons,ih,List.length_cons,clear];omega
def Fits (F:Form n) (a:Age n):Prop:=∀i y x,height (F.mat i y x)≤2^(a i)
theorem pushed (a:Age n) (F:Form n) (i:Fin n) (g:Single) (old:Fits F a):Fits (QuantumNetwork.push F i g) (bump a i):=by
  intro j y x;by_cases eq:j=i
  · subst j
    have tap (b:Bool):height (mul (single g y b) (F.mat i b x))≤2^(a i):=
      (height_mul ..).trans ((Nat.mul_le_mul (single_height g y b) (old i b x)).trans_eq (Nat.one_mul _))
    simp only [QuantumNetwork.push,bump,Function.update_self,comp]
    exact (height_add ..).trans ((Nat.add_le_add (tap false) (tap true)).trans_eq (by rw [pow_succ];omega))
  · simpa only [QuantumNetwork.push,bump,Function.update_of_ne eq] using old j y x
theorem reset_ (a:Age n) (F:Form n) (i j:Fin n) (r:ℕ) (old:Fits F a):Fits (reset F r i j) (clear a i j):=by
  intro k y x;simp only [reset,clear,set2,Function.update_apply];split_ifs <;>first | exact QuantumPolynomial.identity_height .. | exact old k y x
theorem heights (gs:List (Gate n)) (r:ℕ) (F:Form n) (y:Basis n) (a:Age n) (old:Fits F a) (s:ℕ→Bool):
    ∀p∈charged gs r F y a,height (tensor p.1 s)≤2^p.2:=by
  induction gs generalizing a F r with
  | nil=>intro p hp;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp;exact old i _ _
  | cons g gs ih=>
    cases g with
    | single i g=>exact ih _ _ _ (pushed a F i g old)
    | double i j ne g=>
      intro p hp;change p∈_::_::_::_ at hp
      simp only [List.mem_cons] at hp;rcases hp with rfl|rfl|rfl|hp
      · exact old i _ _
      · exact old j _ _
      · exact pair_height .. 
      · exact ih _ _ _ (reset_ a F i j r old) _ hp
def entries (gs:List (Gate n)) (x y:Basis n):=charged gs 0 (start x) y 0
theorem exact_bill (gs:List (Gate n)) (x y:Basis n):
    (entries gs x y).map Prod.fst=list_ gs x y ∧ ((entries gs x y).map Prod.snd).sum=gs.length ∧
    (entries gs x y).length=3*stages gs+n ∧
    ∀s:ℕ→Bool,∀p∈entries gs x y,height (tensor p.1 s)≤2^p.2:=by
  refine ⟨original ..,?_,count_ ..,fun s=>heights _ _ _ _ _ (fun _ b c=>QuantumPolynomial.identity_height b c) s⟩
  simpa [entries] using total gs 0 (start x) y 0
#print axioms exact_bill
end Paper7.QuantumBudget
end
