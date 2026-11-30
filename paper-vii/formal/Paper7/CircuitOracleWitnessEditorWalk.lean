import Paper7.CircuitOracleWitnessEditorState
import Paper7.CircuitOracleWitnessEditorEnd

namespace Paper7.CircuitLanguages.Relativized.WitnessWalk
open WordSimulation.MultiTape WitnessTokens Gates WitnessEditor

theorem copy_step (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p r : List Token) (b : Bool) (t : ℕ)
    (eq:p++(.copy b::r)=script e c):
    Goes A t (configuration e A c p (.copy b::r)) 1 (configuration e A c (p++[.copy b]) r):=by
  let o:=answer e A c p
  let q:=render p o++b::render r []
  have single:=WitnessEditor.plain A t (input e c) q o (base e c+footprint p) (footprint p) (cursor e c p r (.copy b) eq)
  have left:configuration e A c p (.copy b::r)=frame (input e c) q o 3 (base e c+footprint p:ℕ) (footprint p) o.length:=rfl
  have right:configuration e A c (p++[.copy b]) r=frame (input e c) q o 3 (base e c+footprint p+1:ℕ) (footprint p+1:ℕ) o.length:=by
    simp only [configuration,append_copy,copy_render,size_append,footprint,List.append_assoc,List.singleton_append,Nat.add_assoc,o,q]
  rw [left,right];exact single

theorem select_step (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p r : List Token) (t : ℕ)
    (eq:p++(.choose::r)=script e c) (room:addressSize e c≤t):
    ∃v≤5,Goes A t (configuration e A c p (.choose::r)) v (configuration e A c (p++[.choose]) r):=by
  let o:=answer e A c p
  let pre:=render p o
  let rest:=render r []
  let trial:=pre++true::false::rest
  let b:=!A trial
  have trial_:WitnessSearch.address e c (o++[false])=trial:=next_query e A c p r eq
  have bit_:WitnessSearch.choose e A c o=b:=congrArg (fun x=> !A x) trial_
  have n:o.length=width_ p:=WitnessSearch.length ..
  have prior:pre.length=footprint p:=render_length .. 
  have cap:trial.length≤t:=(query_size e A c p r eq).trans_le room
  obtain ⟨v,hv,run⟩:=WitnessEditor.choice A t (input e c) pre rest o (base e c+footprint p) (cursor e c p r .choose eq) cap
  have next_:answer e A c (p++[.choose])=o++[b]:=(append_choice e A c p o rfl).trans (congrArg (fun a=>o++[a]) bit_)
  have span_:footprint (p++[.choose])=footprint p+2:=by rw [size_append];rfl
  have value_:render (p++[.choose]) (o++[b])=pre++WitnessTokens.pair (some b):=choice_render p o b n.symm
  refine ⟨v,hv,?_⟩
  change Goes A t (WitnessEditor.frame (input e c) (pre++true::true::rest) o 3 (base e c+footprint p:ℕ) (footprint p) o.length) v _
  rw [configuration,next_,value_,span_,List.length_append,List.length_singleton]
  simpa only [prior,show base e c+footprint p+2=base e c+(footprint p+2) by omega] using run

theorem walk (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (r p : List Token) (t : ℕ)
    (decomp:p++r=script e c) (room:addressSize e c≤t):
    ∃v≤5*footprint r,Goes A t (configuration e A c p r) v (configuration e A c (script e c) []):=by
  induction r generalizing p t with
  | nil=>rw [List.append_nil] at decomp;exact ⟨0,Nat.zero_le _,by rw [decomp];rfl⟩
  | cons k r ih=>
    have next_:(p++[k])++r=script e c:=by simpa only [List.append_assoc,List.singleton_append] using decomp
    cases k with
    | copy b=>
      have first:=copy_step e A c p r b t decomp
      obtain ⟨u,hu,last⟩:=ih (p++[.copy b]) (t+1) next_ (by omega)
      exact ⟨1+u,by change 1+u≤5*(footprint r+1);omega,join first last⟩
    | choose=>
      obtain ⟨n,hn,first⟩:=select_step e A c p r t decomp room
      obtain ⟨u,hu,last⟩:=ih (p++[.choose]) (t+n) next_ (by omega)
      exact ⟨n+u,by change n+u≤5*(footprint r+2);omega,join first last⟩

theorem executed (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w):
    let M:=WitnessEditor.machine;let x:=Fields.word (input e c);let o:=WitnessSearch.greedy e A c w
    ∃t≤8*addressSize e c+w+4,let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head 2=0 ∧ S.tape 2=RawWriter.sourceCell (Fields.word o):=by
  let q:=WitnessSearch.address e c []
  let Q:=addressSize e c
  let a:=script e c
  let x:=input e c
  let o:=WitnessSearch.greedy e A c w
  let last:=render a o
  have initial_:=WitnessEditor.started A q (flags a)
  have begin_:Goes A 0 (WitnessEditor.machine.initial (Fields.word x)) (3*Q+2) (configuration e A c [] a):=by
    simpa only [configuration,answer,width_,WitnessSearch.greedy,render,List.nil_append,footprint,Nat.add_zero,List.length_nil,original,base,Q,q,a,x,input,addressSize] using initial_
  obtain ⟨v,hv,path⟩:=walk e A c a [] (0+(3*Q+2)) rfl (by change Q≤_;omega)
  have walk_:=join begin_ path
  have out:answer e A c a=o:=by simp only [a,answer,choices,o]
  have os:o.length=w:=WitnessSearch.length ..
  have endConfig:configuration e A c a []=frame x last o 3 x.length Q o.length:=by
    rw [configuration,out,render,List.append_nil]
    simp only [x,size_input,full_size,a,Q,addressSize,last]
  rw [endConfig] at walk_
  obtain ⟨reset,stop⟩:=WitnessEditor.finished A (0+((3*Q+2)+v)) x last o Q
  have done:=join walk_ reset
  have energy:v≤5*Q:=by simpa only [a,full_size,Q,addressSize] using hv
  refine ⟨3*Q+2+v+(o.length+2),by change _≤8*Q+w+4;omega,?_,?_,?_⟩
  · rw [show WitnessEditor.machine.execute A 0 (WitnessEditor.machine.initial (Fields.word x)) _=_ from done];exact stop
  · rw [show WitnessEditor.machine.execute A 0 (WitnessEditor.machine.initial (Fields.word x)) _=_ from done];rfl
  · rw [show WitnessEditor.machine.execute A 0 (WitnessEditor.machine.initial (Fields.word x)) _=_ from done]
    exact funext (fun z=>funext (Preparation.output_cells o z))

end Paper7.CircuitLanguages.Relativized.WitnessWalk
#print axioms Paper7.CircuitLanguages.Relativized.WitnessWalk.executed
