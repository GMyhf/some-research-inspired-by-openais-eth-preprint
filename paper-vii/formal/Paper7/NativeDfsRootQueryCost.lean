import Paper7.NativeDfsRootContracts
import Paper7.NativeDfsPrintedCharge
/-! Charge every local archive routing and canonical-lift request
at the root to the same finite leaf input. The assignment and vertex
are internal enumeration values. The only independent work bounds
are those of the original entry routine. -/
noncomputable section
namespace Paper7.NativeDfsActive
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem RootVisit.cost:∃A e:ℕ,∀v:RootVisit,
    v.q.word.length+(source (Sum.inl v.job)).length+v.job.answer.length+1≤A*(v.graph.start.leaf.source.length+1)^e:=by
  obtain ⟨B,k,query⟩:=OwnerFile.request.size_bound
  obtain ⟨H,h,saved⟩:=LocalCall.lookup.size_bound
  have fee:PolyBound (fun n=>B*(7*(n+1))^k+H*(B*(7*(n+1))^k+1)^h+n*n+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨A,e,?_⟩;intro v
  let leaf:=v.graph.start.leaf;let n:=leaf.source.length
  have size_:=Bare.source_extent leaf
  change v.graph.start.geom.file.length+v.graph.s+v.graph.p+v.graph.ell+(v.graph.V+v.graph.H)+v.graph.E≤n at size_
  have below:=v.vertex.isLt
  have bits:v.q.source.length+1≤7*(n+1):=by
    change (Files.pair (Files.pair v.graph.start.geom.file (List.ofFn v.spin)) (tally v.vertex.val)).length+1≤_
    rw [Product.pair_size,Product.pair_size,List.length_ofFn];simp only [tally,List.length_replicate];omega
  have file:v.q.word.length≤B*(7*(n+1))^k:=(query v.q).trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left bits k))
  have old:=saved v.lookup
  rw [v.physicalSource] at old
  have store:(source (Sum.inl v.job)).length≤H*(B*(7*(n+1))^k+1)^h:=
    old.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left (Nat.add_le_add_right file 1) h))
  have out:v.job.answer.length=v.graph.ell*v.graph.p:=PermissionCoordinateInput.bytes ..
  have reply:v.job.answer.length≤n*n:=out.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have limit:B*(7*(n+1))^k+H*(B*(7*(n+1))^k+1)^h+n*n+1≤A*(n+1)^e:=pay n
  change _≤A*(n+1)^e
  omega

theorem RootVisit.uniform (D:Decider) (d:Fin D.k):
    ∃Z:Decider,∃o:Fin Z.k,∃C e:ℕ,∀(v:RootVisit) (t W:ℕ),
    FileCall.Returns D d (Fields.word v.job.metadata.request) (Fields.word v.job.answer) t W→
    let P:=C*(v.graph.start.leaf.source.length+1)^e
    ∃u≤P+t,FileCall.Returns Z o (Fields.word v.q.word)
      (Fields.word (block v.graph.s v.graph.p v.graph.ell
        (RootWord.lift (PermissionModulusLift.lifted v.graph.s) v.graph.p v.graph.ell v.coefficients))) u (P+W):=by
  obtain ⟨Z,o,A,k,actual⟩:=RootVisit.original D d
  obtain ⟨B,j,bound⟩:=RootVisit.cost
  have fee:PolyBound (fun n=>A*(B*(n+1)^j)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,e,pay⟩:=fee
  refine ⟨Z,o,C,e,?_⟩;intro v t W used
  obtain ⟨u,hu,end_⟩:=actual v t W used
  have limit: A*(v.q.word.length+(source (Sum.inl v.job)).length+v.job.answer.length+1)^k≤
      C*(v.graph.start.leaf.source.length+1)^e:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound v) k)).trans (pay _)
  exact ⟨u,hu.trans (Nat.add_le_add_right limit t),space_mono end_ (Nat.add_le_add_right limit W)⟩

end Paper7.NativeDfsActive
#print axioms Paper7.NativeDfsActive.RootVisit.uniform
