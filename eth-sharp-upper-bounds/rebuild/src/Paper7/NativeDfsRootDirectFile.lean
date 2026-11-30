import Paper7.NativeDfsRootDirect
/-! The direct branch of the original seven-field root begins at
the original graph bytes and finishes with one complete standard
little-endian coefficient file. Extra basis coordinates are physically
skipped on export; the original evaluator's space is additive. -/
noncomputable section
namespace Paper7.NativeDfsActive.Direct
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open PermissionCoordinateInput PermissionModulusSchedule PermissionJetRingRegisters NativeDfsLagrange.Original
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem tuple_extent (v:Fin k→ℕ) (j:Fin k):v j≤(tuple v).length:=by
  induction k with
  | zero=>exact j.elim0
  | succ k ih=>
    rw [tuple,Product.pair_size];simp only [tally,List.length_replicate]
    refine Fin.cases (by omega) (fun i=>?_) j
    have small:=ih (v∘Fin.succ) i
    change v i.succ≤_ at small
    omega

theorem OriginalGraph.field_size (g:OriginalGraph) (j:Fin 7):g.fields j≤g.source.length:=by
  have len:=tuple_extent g.fields j
  unfold NativeDfsActive.OriginalGraph.source;rw [Product.pair_size];omega

def Problem.source (h:Problem):Word:=h.g.source
def Problem.arr (h:Problem):=array (PermissionModulusLift.lifted h.g.s) (PermissionModulusLift.monic h.g.s)
  (real_degree h.g.s) h.claim
def Problem.answer (h:Problem):Word:=words h.g.p h.g.ell (fun j=>h.arr j 0)
def Problem.returnFile (h:Problem):Word:=Files.pair h.out h.source

theorem Problem.requested:Prints Problem.source (fun h=>h.g.start.leaf.source):=
  (OriginalGraph.boot.then_ (Rooted.sourceFile.reindex NativeDfsActive.OriginalGraph.start)).reindex Problem.g

theorem Problem.exported:Prints Problem.returnFile Problem.answer:=by
  have s:=copy Problem.returnFile
  have w:Prints Problem.returnFile (fun h=>tally h.g.p):=s.second.then_ ((NativeDfsActive.OriginalGraph.field 5).reindex Problem.g)
  have l:Prints Problem.returnFile (fun h=>tally h.g.ell):=s.second.then_ ((NativeDfsActive.OriginalGraph.field 6).reindex Problem.g)
  have e:Prints Problem.returnFile (fun h=>tally (degree h.g.s)):=
    s.second.then_ ((NativeDfsActive.OriginalGraph.boot.then_ (Rooted.extension.reindex NativeDfsActive.OriginalGraph.start)).reindex Problem.g)
  exact ReturnWord.ordinary Problem.returnFile (fun h=>h.g.p) (fun h=>h.g.ell) (fun h=>degree h.g.s) Problem.arr w l e s.first
    (fun h=>(capacity h.g.s).2.2.1)

theorem Problem.out_bound (h:Problem):h.out.length≤h.source.length*(4*(h.source.length+2))*h.source.length:=by
  let n:=h.source.length
  have s:h.g.s≤n:=OriginalGraph.field_size h.g 3
  have w:h.g.p≤n:=OriginalGraph.field_size h.g 5
  have l:h.g.ell≤n:=OriginalGraph.field_size h.g 6
  have d:degree h.g.s≤4*(n+2):=Nat.mul_le_mul_left 4 (((bounds h.g.s).2.2.2).trans (Nat.add_le_add_right s 2))
  exact (RingFiles.width h.g.s h.g.p h.g.ell h.claim).le.trans (Nat.mul_le_mul (Nat.mul_le_mul l d) w)

attribute [local irreducible] Problem.out Problem.answer Problem.source

theorem ordinary (D:Decider) (d:Fin D.k):∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(h:Problem) (T W:ℕ),
    h.valid D d T W→let P:=C*(h.source.length+1)^e
    ∃t≤(2^h.g.E+1)*(P+784*(h.g.V+h.g.H+1)*T),FileCall.Returns Z o (Fields.word h.source)
      (Fields.word h.answer) t (P+256*W):=by
  obtain ⟨L,l,A,a,leaf⟩:=rooted D d
  obtain ⟨Z,o,B,b,post⟩:=callback Problem.requested Problem.exported L l
  obtain ⟨J,j,intSize⟩:=Problem.requested.size_bound
  have fee:PolyBound (fun n=>A*(J*(n+1)^j+1)^a+B*(n+n*(4*(n+2))*n+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro h T W ok
  let n:=h.source.length;let S:=A*(h.g.start.leaf.source.length+1)^a
  let H:=B*(n+h.out.length+1)^b;let P:=C*(n+1)^e
  obtain ⟨t,ht,end_⟩:=leaf h T W ok
  obtain ⟨v,hv,done_⟩:=post h t (S+256*W) end_
  have req:S≤A*(J*(n+1)^j+1)^a:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (intSize h) 1) a)
  have cap:H≤B*(n+n*(4*(n+2))*n+1)^b:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by have:=h.out_bound;change _≤n*(4*(n+2))*n at this;omega) b)
  have cost:S+H≤P:=(Nat.add_le_add req cap).trans (pay n)
  change v≤H+t at hv
  let O:=2^h.g.E+1;let E:=784*(h.g.V+h.g.H+1)*T
  change t≤O*(S+E) at ht
  have hh:H≤O*H:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
  have bound:=Nat.mul_le_mul_left O (Nat.add_le_add_right cost E)
  change O*(S+H+E)≤O*(P+E) at bound
  rw [Nat.mul_add O (S+H),Nat.mul_add O S] at bound
  rw [Nat.mul_add] at ht
  refine ⟨v,by change v≤O*(P+E);omega,space_mono done_ ?_⟩
  change H+(S+256*W)≤P+256*W;omega

end Paper7.NativeDfsActive.Direct
#print axioms Paper7.NativeDfsActive.Direct.ordinary
