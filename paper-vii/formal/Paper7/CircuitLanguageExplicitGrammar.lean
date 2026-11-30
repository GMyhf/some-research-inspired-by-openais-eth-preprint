import Paper7.CircuitLanguageExplicitSource

/-! Reassemble an arbitrary successful candidate into a genuine
original C1 decoder input. The declared counts match the actual
header bytes, complete topological gate body and output pointer. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open NativeBinary CircuitEncoding ResidueSegments

def bodySize (s : Shape ℕ):=(s.B+1)+(s.B+(s.B+(s.g*(6+2*s.B)+s.B)))
def core (raw : ℤ→Bool) (s : Shape ℕ):=view raw (layout s).tag (bodySize s)

theorem chunks_core (raw : ℤ→Bool) (s : Shape ℕ):
    let l:=layout s
    core raw s=view raw l.tag (s.B+1)++(view raw l.inputs s.B++(view raw l.gates s.B++
      (view raw l.table (s.g*(6+2*s.B))++view raw l.out s.B))):=by
  let l:=layout s
  let lens:List ℕ:=[s.B+1,s.B,s.B,s.g*(6+2*s.B),s.B]
  have total:lens.sum=bodySize s:=by simp only [lens,bodySize,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [core,←total,←joined]
  simp only [lens,parts,List.flatten_cons,List.flatten_nil,List.append_nil];rfl

def parsed (raw : ℤ→Bool) (s : Shape ℕ):Option Code.Packed:=do
  let p←decode s.w (source raw s.g s.B (layout s).table) s.g
  let o←Code.wire s.w s.g (ExplicitAddress.numeric raw (layout s).out s.B)
  return ⟨s.w,⟨s.g,p,o⟩⟩

theorem read_core (raw : ℤ→Bool) (s : Shape ℕ)
    (head_ : ResidueHeaders.Header raw (layout s).tag s.B)
    (nw : ExplicitAddress.numeric raw (layout s).inputs s.B=s.w)
    (ng : ExplicitAddress.numeric raw (layout s).gates s.B=s.g) :
    Code.read (core raw s)=parsed raw s:=by
  let l:=layout s
  let t:=view raw l.out s.B
  have table:=read_table raw s.w s.g s.B l.table s.g le_rfl t
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at table
  have output : Code.readNumber s.B t=some (ExplicitAddress.numeric raw l.out s.B,([]:List Bool)):=by
    simpa only [List.append_nil] using read_number raw l.out s.B []
  have h0 : view raw l.tag (s.B+1)=Fields.unary s.B:=head_
  rw [chunks_core]
  change Code.read (view raw l.tag (s.B+1)++(view raw l.inputs s.B++(view raw l.gates s.B++(view raw l.table (s.g*(6+2*s.B))++t))))=_
  rw [h0]
  simp only [Code.read,Code.parse,Fields.read_unary,read_number,Option.bind_eq_bind,Option.bind_some]
  change ExplicitAddress.numeric raw l.inputs s.B=s.w at nw
  change ExplicitAddress.numeric raw l.gates s.B=s.g at ng
  rw [nw,ng,table]
  have rhs : parsed raw s=(do let p←decode s.w (source raw s.g s.B l.table) s.g;let o←Code.wire s.w s.g (ExplicitAddress.numeric raw l.out s.B)
                              return (⟨s.w,⟨s.g,p,o⟩⟩ : Code.Packed)):=rfl
  rw [rhs]
  cases h:decode s.w (source raw s.g s.B l.table) s.g <;>
    cases o:Code.wire s.w s.g (ExplicitAddress.numeric raw l.out s.B) <;>simp [output,o]

theorem outer (q aux : List Bool):
    let m:=tape q aux
    ResidueHeaders.Header m 0 q.length ∧ view m (q.length+1) q.length=q ∧
      view m (2*q.length+1) aux.length=aux:=by
  let m:=tape q aux
  have all_:=full q aux
  obtain ⟨first,rest⟩:=view_split m 0 (Fields.unary q.length) (q++aux) all_
  rw [unary_length,Nat.zero_add] at rest
  obtain ⟨qpart,proof_⟩:=view_split m (q.length+1) q aux rest
  rw [unary_length] at first
  refine ⟨first,qpart,?_⟩
  rwa [show 2*q.length+1=q.length+1+q.length by omega]

theorem header_query (q aux : List Bool) (s : Shape ℕ) (N : ℕ) (valid : Flags s N (tape q aux)):
    q=Fields.unary s.w++core (tape q aux) s ∧ (layout s).assignment=2*q.length+1:=by
  let l:=layout s
  let m:=tape q aux
  obtain ⟨outer_,pins,_,_⟩:=valid
  obtain ⟨head_,qfile,_⟩:=outer q aux
  have size_:l.size=q.length:=unique_header m 0 l.size q.length outer_ head_
  have pin_:l.pins=q.length+1:=congrArg (·+1) size_
  have width : q.length=(s.w+1)+bodySize s:=by rw [←size_];dsimp only [l,layout,positions,id_eq,bodySize];ring
  have tag_:l.pins+(s.w+1)=l.tag:=rfl
  have fields : view m l.pins (s.w+1)=Fields.unary s.w:=pins
  refine ⟨?_,by rw [(dimensions s).1,size_]⟩
  calc
    q=view m l.pins q.length:=by rw [pin_];exact qfile.symm
    _=Fields.unary s.w++core m s:=by rw [width,view_append,fields,tag_];rfl

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.read_core


