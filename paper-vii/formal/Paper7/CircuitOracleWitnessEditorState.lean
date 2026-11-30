import Paper7.CircuitOracleWitnessEditorStart
import Paper7.CircuitOracleWitnessEditorChoice
import Paper7.CircuitOracleWitnessTokenSource

namespace Paper7.CircuitLanguages.Relativized.WitnessWalk
open WordSimulation.MultiTape WitnessTokens Gates

def addressSize (e : ℕ→ℕ) (c : Circuit w):=(WitnessSearch.address e c []).length
def base (e : ℕ→ℕ) (c : Circuit w):=2*addressSize e c+1
def input (e : ℕ→ℕ) (c : Circuit w):=WitnessScript.encode (WitnessSearch.address e c []) (flags (script e c))
def answer (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p : List Token):=WitnessSearch.greedy e A c (width_ p)
def configuration (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p r : List Token):=
  let s:=answer e A c p;let bits:=render p s++render r []
  WitnessEditor.frame (input e c) bits s 3 (base e c+footprint p:ℕ) (footprint p) s.length

theorem size_input (e : ℕ→ℕ) (c : Circuit w):(input e c).length=base e c+addressSize e c:=by
  change (WitnessEditor.coded (WitnessSearch.address e c [])++false::flags (script e c)).length=_
  simp only [List.length_append,WitnessEditor.coded_size,List.length_cons,flags_length,full_size,base,addressSize];omega

theorem cursor (e : ℕ→ℕ) (c : Circuit w) (p r : List Token) (k : Token) (eq:p++k::r=script e c):
    WitnessEditor.Bit (input e c) (base e c+footprint p) (match k with | .copy _=>false | .choose=>true):=by
  let q:=WitnessSearch.address e c []
  let pre:=WitnessEditor.coded q++[false]++flags p
  have len:pre.length=base e c+footprint p:=by simp only [pre,List.length_append,WitnessEditor.coded_size,List.length_singleton,flags_length,base,addressSize,q]
  rw [←len]
  cases k with
  | copy b=>
    have shape:input e c=pre++false::flags r:=by rw [input,←eq,flag_append];simp only [pre,q,WitnessScript.encode,WitnessEditor.coded,List.append_assoc,List.singleton_append];rfl
    rw [shape];exact WitnessEditor.before pre false _
  | choose=>
    have shape:input e c=pre++true::false::flags r:=by rw [input,←eq,flag_append];simp only [pre,q,WitnessScript.encode,WitnessEditor.coded,List.append_assoc,List.singleton_append];rfl
    rw [shape];exact WitnessEditor.before pre true _

theorem query_size (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p r : List Token) (eq:p++(.choose::r)=script e c):
    let s:=answer e A c p
    (render p s++true::false::render r []).length=addressSize e c:=by
  have sz:=congrArg footprint eq
  simp only [size_append,footprint,full_size] at sz
  simp only [List.length_append,List.length_cons,render_length,addressSize];omega

theorem next_query (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p r : List Token) (eq:p++(.choose::r)=script e c):
    let s:=answer e A c p
    WitnessSearch.address e c (s++[false])=render p s++true::false::render r []:=by
  let s:=answer e A c p
  have n:s.length=width_ p:=WitnessSearch.length .. 
  change WitnessSearch.address e c (s++[false])=render p s++true::false::render r []
  rw [←original,←eq,rendered,prefix_fixed p s [false] n.symm,←n,List.drop_left]
  rfl

theorem append_copy (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p : List Token) (b : Bool):
    answer e A c (p++[.copy b])=answer e A c p:=by simp [answer,width_append,width_]
theorem append_choice (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (p : List Token) (s : Word)
    (eq:s=answer e A c p):answer e A c (p++[.choose])=s++[WitnessSearch.choose e A c s]:=by
  rw [eq];change WitnessSearch.greedy e A c (width_ (p++[.choose]))=_
  rw [width_append];rfl

theorem copy_render (p : List Token) (s : Word) (b : Bool):(render (p++[.copy b]) s)=render p s++[b]:=by rw [rendered];rfl
theorem choice_render (p : List Token) (s : Word) (b : Bool) (enough:width_ p=s.length):
    render (p++[.choose]) (s++[b])=render p s++WitnessTokens.pair (some b):=by
  rw [rendered,prefix_fixed p s [b] enough,enough,List.drop_left];simp only [render,List.head?_cons,List.append_nil]

end Paper7.CircuitLanguages.Relativized.WitnessWalk
#print axioms Paper7.CircuitLanguages.Relativized.WitnessWalk.next_query
