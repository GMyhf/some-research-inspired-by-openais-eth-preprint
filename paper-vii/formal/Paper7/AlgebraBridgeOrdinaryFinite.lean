import Paper7.AlgebraBridgeOrdinaryGraphOps
import Paper7.NativeValueWordCompare

/-! A fixed finite base case is an actual ordinary file routine:
compare the full occupied source with each of a fixed finite list of
keys and print its associated constant output. This lemma is used
only for graphs with at most six vertices. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeMoment CircuitLanguages

theorem prints_respects {α:Type} {s out:α→Word} (h:Prints s out)
    {a b:α} (same:s a=s b):out a=out b:=by
  obtain ⟨D,o,F,A,e,clk,written⟩:=h
  have eq_:=congrArg F (congrArg Fields.word same)
  rw [written a,written b] at eq_
  simpa only [Fields.bits_word] using congrArg Fields.bits eq_

theorem pair_injective {a b c d:Word} (h:pair a b=pair c d):a=c ∧ b=d:=by
  let src:=fun p:Word×Word=>pair p.1 p.2
  exact ⟨prints_respects (fst_ Prod.fst Prod.snd:Prints src Prod.fst) (a:=(a,b)) (b:=(c,d)) h,
    prints_respects (snd_ Prod.fst Prod.snd:Prints src Prod.snd) (a:=(a,b)) (b:=(c,d)) h⟩

theorem bits_map (n:ℕ) (f:ℕ→Bool):bits n f=(List.range n).map f:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold bits blocks at *
    rw [List.range_succ,List.flatMap_append,List.map_append,List.flatMap_singleton,List.map_singleton,ih]

theorem table_ofFn {n:ℕ} (f:Fin n→Bool):table f=List.ofFn f:=by
  change bits n (extended f)=_
  rw [bits_map]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,List.length_ofFn]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact extended_at f ⟨i,by simpa only [List.length_ofFn] using hj⟩

theorem table_injective {n:ℕ}:Function.Injective (@table n):=by
  intro a b h
  rw [table_ofFn,table_ofFn] at h
  exact List.ofFn_inj.mp h

theorem graph_raw_injective:Function.Injective GraphFile.raw:=by
  rintro ⟨n,e⟩ ⟨m,f⟩ h
  obtain ⟨num,body⟩:=pair_injective h
  have same:n=m:=by
    have z:=congrArg List.length num
    simpa only [tally,List.length_replicate] using z
  subst m
  have cells:GraphFile.cells ⟨n,e⟩=GraphFile.cells ⟨n,f⟩:=table_injective body
  have edges:e=f:=by
    funext i j
    have z:=congrFun cells (finProdFinEquiv (i,j))
    simpa only [GraphFile.cells,Equiv.symm_apply_apply] using z
  subst f;rfl

theorem arc_raw_injective:Function.Injective ArcQuery.raw:=by
  rintro ⟨g,a,d⟩ ⟨h,b,e⟩ same
  obtain ⟨graph,args⟩:=pair_injective same
  have eq_:g=h:=graph_raw_injective graph
  subst h
  obtain ⟨root,last⟩:=pair_injective args
  have ab:a=b:=Fin.ext (by
    have z:=congrArg List.length root
    simpa only [tally,List.length_replicate] using z)
  have de:d=e:=Fin.ext (by
    have z:=congrArg List.length last
    simpa only [tally,List.length_replicate] using z)
  subst b;subst e;rfl

def dispatch:List (Word×Word)→Word→Word
  | [],_=>[]
  | (key,value)::xs,input=>if input=key then value else dispatch xs input

theorem dispatch_file {α:Type} (s:α→Word) (rules:List (Word×Word)):
    Prints s (fun x=>dispatch rules (s x)):=by
  induction rules with
  | nil=>exact constant s []
  | cons r rest ih=>
    have flag:Prints s (fun x=>[decide (s x=r.1)]):=
      ((copy s).both (constant s r.1)).then_ (NativeValueOracle.WordCompare.equal.reindex (fun x=>(s x,r.1)))
    apply (NativeDfsLeaf.MaskFile.choose flag (constant s r.2) ih).congr
    intro x;simp only [dispatch,decide_eq_true_eq]

theorem dispatch_correct (rules:List (Word×Word)) (input out:Word)
    (present:(input,out)∈rules) (consistent:∀p∈rules,p.1=input→p.2=out):
    dispatch rules input=out:=by
  induction rules with
  | nil=>simp only [List.not_mem_nil] at present
  | cons p rest ih=>
    by_cases eq_:input=p.1
    · rw [dispatch,if_pos eq_]
      exact consistent p List.mem_cons_self eq_.symm
    · rw [dispatch,if_neg eq_]
      have mem:(input,out)∈rest:=by
        rcases List.mem_cons.mp present with h|h
        · exact False.elim (eq_ (congrArg Prod.fst h))
        · exact h
      exact ih mem (fun q h=>consistent q (List.mem_cons_of_mem p h))

theorem finite_file {α:Type} [Fintype α] (s out:α→Word) (injective:Function.Injective s):
    Prints s out:=by
  let rules:List (Word×Word):=(Finset.univ:Finset α).toList.map (fun x=>(s x,out x))
  apply (dispatch_file s rules).congr
  intro x
  apply dispatch_correct
  · exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_univ x),rfl⟩
  · intro p hp eq_
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hp
    have same:y=x:=injective eq_
    exact congrArg out same

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.arc_raw_injective
#print axioms Paper7.PermissionBridgeOrdinary.finite_file
