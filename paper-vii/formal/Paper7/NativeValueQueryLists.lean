import Paper7.NativeValueQueryPlan
import Paper7.NativeDfsLeafMaskFile

/-! A single real ordinary request writer selects between physically
tagged domains or collects all polynomially many component lists.
The resulting oracle batch preserves the exact chronological order. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation

theorem OneRound.source_congr {α:Type} {A:Files.Word→Bool} {src other out:α→Files.Word}
    (h:OneRound A src out) (eq:∀a,src a=other a):OneRound A other out:=by
  rwa [←funext eq]

theorem OneRound.append {α:Type} {A:Files.Word→Bool} {src l r:α→Files.Word}
    (left:OneRound A src l) (right:OneRound A src r):OneRound A src (fun a=>l a++r a):=by
  obtain ⟨p,mp,hp⟩:=left;obtain ⟨q,mq,hq⟩:=right
  refine ⟨fun a=>p a++q a,(mp.append mq).congr (fun _=>(List.flatMap_append ..).symm),?_⟩
  intro a;simp only [List.map_append,hp,hq]

theorem OneRound.tagged {L R:Type} {A:Files.Word→Bool} (s:L→Files.Word) (t:R→Files.Word)
    (x:L→Files.Word) (y:R→Files.Word) (left:OneRound A (fun l=>false::s l) x)
    (right:OneRound A (fun r=>true::t r) y):
    OneRound A (Sum.elim (fun l=>false::s l) (fun r=>true::t r)) (Sum.elim x y):=by
  obtain ⟨p,mp,hp⟩:=left;obtain ⟨q,mq,hq⟩:=right
  let src:L⊕R→Files.Word:=Sum.elim (fun l=>false::s l) (fun r=>true::t r)
  let mark:L⊕R→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  let rest:L⊕R→Files.Word:=Sum.elim s t
  have same:src=fun a=>mark a::rest a:=by funext z;cases z <;>rfl
  have flag:Prints src (fun a=>[mark a]):=same ▸ NativeDfsLeaf.MaskFile.takeBit mark rest
  refine ⟨Sum.elim p q,Computes.partition src _ mark flag Sum.inl Sum.inr mp mq ?_,?_⟩
  · intro a;cases a with
    | inl v=>exact .inl ⟨v,rfl,rfl⟩
    | inr v=>exact .inr ⟨v,rfl,rfl⟩
  · intro a;cases a with
    | inl v=>exact hp v
    | inr v=>exact hq v

theorem OneRound.many {α:Type} {A:Files.Word→Bool} (src:α→Files.Word) (N:α→ℕ)
    (f:(a:α)→Fin (N a)→Files.Word) (count_:Prints src (fun a=>tally (N a)))
    (items:OneRound A (fun z:Σa,Fin (N a)=>pair (src z.1) (tally z.2.val)) (fun z=>f z.1 z.2)):
    OneRound A src (fun a=>(List.finRange (N a)).flatMap (f a)):=by
  obtain ⟨asks,made,ok⟩:=items
  let chunk:α→ℕ→Files.Word:=fun a j=>if h:j<N a then Scratch.Map.records (asks ⟨a,⟨j,h⟩⟩) else []
  have one:Computes (fun z:Σa,Fin (N a)=>pair (src z.1) (tally z.2.val)) (fun z=>chunk z.1 z.2.val):=by
    exact made.congr (fun z=>by simp only [chunk,dif_pos z.2.isLt])
  let queries:=fun a=>(List.finRange (N a)).flatMap (fun j=>asks ⟨a,j⟩)
  refine ⟨queries,(collected src N chunk count_ one).congr ?_,?_⟩
  · intro a;change (List.range (N a)).flatMap (chunk a)=Scratch.Map.records (queries a)
    rw [←List.map_coe_finRange,List.flatMap_map];unfold queries Scratch.Map.records;rw [List.flatMap_assoc]
    apply List.flatMap_congr;intro j _;simp only [chunk,dif_pos j.isLt];rfl
  · intro a;change ((List.finRange (N a)).flatMap _).map A=_
    rw [List.map_flatMap];apply List.flatMap_congr;intro j _;exact ok ⟨a,j⟩

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.OneRound.many
