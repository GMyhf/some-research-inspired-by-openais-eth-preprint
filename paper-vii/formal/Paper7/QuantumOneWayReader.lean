import Paper7.QuantumOneWayUncapped

/-! One original marginal query per reached position on the same
one-way stream. A returned one uses P-P0 without querying its sibling. -/
noncomputable section
namespace Paper7.QuantumOneWay
open QuantumSurd QuantumDyadic QuantumSampler QuantumCircuit
open QuantumFrontier (Basis)
theorem used (p a:Pair) (f:Decision→List Bool→A) (t j:ℕ) (w:List Bool):∃d v,read p a f t j w=f d v ∧ v.IsSuffix w:=by
  induction w generalizing t j with
  | nil=>exact ⟨_,[],rfl,⟨[],rfl⟩⟩
  | cons b w ih=>
    cases h:cell p a t j with
    | zero=>exact ⟨.zero,_,by rw [read,h],⟨[],rfl⟩⟩
    | one=>exact ⟨.one,_,by rw [read,h],⟨[],rfl⟩⟩
    | more=>obtain ⟨d,v,eq,sub⟩:=ih (t+1) (2*j+b.toNat);exact ⟨d,v,by rw [read,h,eq],sub.trans (List.suffix_cons ..)⟩
theorem transform (p a:Pair) (f:Decision→List Bool→A) (g:A→B) (t j:ℕ) (w:List Bool):
    g (read p a f t j w)=read p a (fun d v=>g (f d v)) t j w:=by
  induction w generalizing t j with | nil=>rfl | cons b w ih=>cases h:cell p a t j <;>simp [read,h,ih]
def report (b:Bool) (res:ℕ×Option (Bits n)):ℕ×Option (Bits (n+1)):=⟨res.1+1,res.2.map (fun y=>(b,y))⟩
def controller (query:List Bool→Pair):(n:ℕ)→List Bool→Pair→List Bool→ℕ×Option (Bits n)
  | 0,_,_,_ =>(0,some ())
  | n+1,pre,p,w=>
    let a:=query (pre++[false])
    read p a (fun d v=>match d with
      | .zero=>report false (controller query n (pre++[false]) a v)
      | .one=>report true (controller query n (pre++[true]) (sub p a) v)
      | .more=>(1,none)) 0 0 w
theorem queries (query:List Bool→Pair) (n:ℕ) (pre:List Bool) (p:Pair) (w:List Bool):(controller query n pre p w).1≤n:=by
  induction n generalizing pre p w with
  | zero=>rfl
  | succ n ih=>
    unfold controller;obtain ⟨d,v,eq,_⟩:=used p (query (pre++[false])) _ 0 0 w
    rw [eq];cases d with
    | zero=>exact Nat.succ_le_succ (ih _ _ _)
    | one=>exact Nat.succ_le_succ (ih _ _ _)
    | more=>change 1≤n+1;omega
theorem same_run (F:QuantumSampler.Tree n) (query:List Bool→Pair) (pre:List Bool) (p:Pair) (initial:p=total F)
    (values:∀s,query (pre++s)=lookup F s) (w:List Bool):(controller query n pre p w).2=run F w:=by
  subst p;induction F generalizing w pre with
  | leaf=>rfl
  | split A B ih jh=>
    have ask_:query (pre++[false])=total A:=by simpa [lookup] using values [false]
    have le_ (s:List Bool):query ((pre++[false])++s)=lookup A s:=by simpa only [List.append_assoc,List.cons_append,List.nil_append] using values (false::s)
    have ri_ (s:List Bool):query ((pre++[true])++s)=lookup B s:=by simpa only [List.append_assoc,List.cons_append,List.nil_append] using values (true::s)
    simp only [controller,ask_,QuantumSampler.total,run]
    change Prod.snd (read _ _ _ 0 0 w)=_
    rw [transform _ _ _ Prod.snd];apply congrArg (fun f=>read (add (total A) (total B)) (total A) f 0 0 w)
    funext d v;cases d with
    | zero=>exact congrArg (Option.map (fun y=>(false,y))) (ih _ le_ v)
    | one=>simp only [sub_add];exact congrArg (Option.map (fun y=>(true,y))) (jh _ ri_ v)
    | more=>rfl
theorem original (gs:List (Gate n)) (x:Basis n) (w:List Bool):
    let z:=controller (QuantumOutputs.query gs x) n [] (QuantumOutputs.initial gs) w
    z.1≤n ∧ z.2=run (QuantumOutputs.source gs x) w:=by
  refine ⟨queries ..,same_run _ _ [] _ (QuantumOutputs.initial_root gs x) ?_ w⟩
  exact QuantumOutputs.original_query gs x
#print axioms original
end Paper7.QuantumOneWay
end
