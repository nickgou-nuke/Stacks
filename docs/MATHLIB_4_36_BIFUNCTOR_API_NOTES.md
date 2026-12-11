# Mathlib 4.36 API notes for the Stacks port

This note records focused compatibility findings from selected owners in the local Stacks candidate on Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It is not a report that the Stacks port or every API error is complete.

## Baseline and source

The generated API discussed here comes from Mathlib's `Functor.map₂HomologicalComplex` definition. In the pinned source, the functor's object map is defined using `HomologicalComplex.mapBifunctorMap (𝟙 K₁) g`:

- [Pinned Mathlib Bifunctor.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Bifunctor.lean#L300-L315)
- [Mathlib 4.36 Bifunctor API documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Homology/Bifunctor.html)

The `@[simps]` declaration generates the theorem:

```lean
Functor.map₂HomologicalComplex_obj_map
```

Its relevant shape is:

```lean
((F.map₂HomologicalComplex c₁ c₂ c).obj K₁).map g =
  HomologicalComplex.mapBifunctorMap (𝟙 K₁) g F c
```

The generated theorem was checked with Lean under the pinned package environment. It is useful when a proof alternates between the functor view and the explicit `mapBifunctorMap` view.

## Normalizing a mapped morphism

Given a local abbreviation

```lean
let Ψ := (F.map₂HomologicalComplex c c c).obj G
```

rewrite `Ψ.map g` to the explicit Mathlib implementation when an adjacent lemma expects `mapBifunctorMap`:

```lean
rw [Functor.map₂HomologicalComplex_obj_map F c c c G g]
```

For example, the cochain map induced by `mappingCone.inr φ` can be converted before applying a cochain-level `ofHom` identity. This made the corresponding `hinr`, `hRF`, and `hRS` steps in the local `LeftFactorTriangulated` candidate explicit.

The reverse rewrite is useful when the goal is to apply functor laws such as `Functor.map_id` or `Functor.map_comp`:

```lean
rw [← Functor.map₂HomologicalComplex_obj_map F c c c G (𝟙 X),
  Functor.map_id]
```

This converts `mapBifunctorMap (𝟙 G) (𝟙 X)` into `Ψ.map (𝟙 X)`, exposing the identity law. For composite maps, normalize the `mapBifunctorMap` expression back to `Ψ.map` before using `Functor.map_comp`.

These rewrites are API normalization steps; they do not prove the mapping-cone identities themselves. The cone relations, component types, and shift compatibility still need their own proofs.

## Carrier and transparency behavior

In the two mapping-cone declarations, the component types also appear as either

```lean
((F.map₂HomologicalComplex c c c).obj G).obj X
```

or the equivalent totalized bifunctor object `G.mapBifunctor X F c`. Keep the direction of each generated object theorem explicit where Lean does not unfold the two views at the needed transparency.

The focused `LeftFactorTriangulated` target compiled after the candidate used the generated map theorem at the map conversions and scoped the following settings to the two declarations whose elaboration needed the additional definitional-equality transparency:

```lean
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
```

These settings are scoped; they are not a substitute for proving the component equalities. Avoid broad global transparency changes.

## Flipped right-factor map

The corresponding right-factor proof uses the flipped bifunctor construction. Its second triangle square needs the generic `Functor.flip_obj_map` equation to expose the map of the flipped functor before applying the mapping-cone component identity.

- [Pinned Mathlib Currying source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Currying.lean)
- [Functor Currying API documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Functor/Currying.html)

Use the equation locally at the expression being normalized; do not unfold the complete flipped bifunctor.

## Focused validation evidence

In the local candidate worktree, the following owner targets compiled against the pinned dependencies:

```bash
lake build StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
lake build StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
```

The LeftFactor target was freshly compiled after the recorded edits in this work session. The RightFactor target also returned success in the focused check; it was satisfied from the existing Lake cache in the latest check, with an earlier focused compiler run recorded for that owner. These results cover these two owner modules only. They do not establish that all Stacks files compile at Mathlib 4.36.0.

The candidate worktree used for these checks has local, uncommitted migration edits and is not the source branch of this documentation PR. The current public fork's `mathlib-v4.36.0` branch has a separate metadata inconsistency: its `lean-toolchain` selects 4.36.0 while its README describes 4.35.0. This note uses the toolchain and dependency manifest as the version evidence; that README discrepancy should be corrected separately.


## Function-form coproduct instances and cokernel comparison

A separate adequate-functor owner exposed two more pinned-4.36 API details.

### `HasCoproducts` is function-form

For the functor category of abelian groups, `HasCoproducts.{u} C` is supplied as a function assigning a colimit instance to each index type. Build it directly:

```lean
have : HasCoproducts.{w} (Dᵒᵖ ⥤ Ab.{w}) :=
  fun _ => functorCategoryHasColimitsOfShape
```

The previous structure-literal form `⟨fun _ => functorCategoryHasColimitsOfShape⟩` fails because the expected type is a function, not an inductive structure with one constructor. The same form is used in the sibling Stacks owner `CokernelToExtension`.

### `cokernelEpiComp` takes the epi first

Pinned Mathlib defines:

```lean
cokernelEpiComp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] [HasCokernel g]
```

- [Pinned Mathlib Kernels.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Kernels.lean#L980-L985)

When `cover' : P ⟶ F` is the epimorphic cover and `φ : F ⟶ M` is the target map, use:

```lean
cokernelEpiComp cover' φ
```

This gives the comparison from `cokernel (cover' ≫ φ)` to `cokernel φ`. Reversing the arguments asks Lean for `Epi φ`, which is not the hypothesis and is mathematically the wrong map to require.

### Focused validation

After these two changes, the local candidate's exact owner target compiled:

```bash
lake build StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.DomainCokernelToExtension
```

This is owner-level evidence only. It does not certify the stable consumer or the complete Stacks corpus.



## Function-form coproduct instance in Cech vanishing

The first focused Lake build of
`StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoverings`
failed at its local instance declaration:

```lean
HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) := ⟨fun _ => inferInstance⟩
```

Mathlib 4.36 expects `HasCoproducts` as a function assigning colimits to each discrete index type, so the structure literal is invalid. The verified repair is:

```lean
HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max v w}) := fun _ => inferInstance
```

This is the same API shape already used in the candidate's adequate-functor `Colimits` owner. The pinned source references for the function-form abbreviation and functor-category colimits are linked above in the [exact-colimit instance section](#discrete-exact-colimit-instance-search).

### Focused validation

The initial named Lake target failed after 242 seconds at the invalid constructor syntax. After the one-line repair, the same target compiled successfully at `[4804/4805]` in 191 seconds. The retry compiled this owner only; this is not a full-package result.


## Cokernel map square orientation

In the pinned source, `cokernel.map` takes the square equation in the orientation

```lean
f ≫ q = p ≫ f'
```

for vertical maps `f, f'` and horizontal maps `p, q`:

- [Pinned Mathlib Kernels.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Kernels.lean#L820-L825)

Thus a square hypothesis already stated as `α ≫ T.f = f ≫ β` is passed directly to `cokernel.map α β f T.f`. Passing its symmetry asks Lean for the opposite equation. This orientation is distinct from other fields of a `ShortComplex`; check each field's declared equation instead of mechanically reusing `w` or `w.symm`.

The adapted `StacksCore/Algebra/Homology/ShortComplex/SnakeLemma.lean` was checked directly with Lean and passed.

## Free abelian group namespace

The pinned Mathlib API uses `FreeAbelianGroup` and its namespace for free abelian groups; the candidate's older `FreeAddCommGroup` references in this owner were migrated to `FreeAbelianGroup`, including `of`, `lift`, and `lift_ext`.

- [Pinned Mathlib FreeAbelianGroup Finsupp source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAbelianGroup/Finsupp.lean)
- [Pinned Mathlib FreeAbelianGroup construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeAbelianGroup/Basic.lean)

Direct single-file Lean checks passed for the adapted `StacksCore/Algebra/FreeAbelianGroup/Finsupp.lean` and `StacksFrontier/Algebra/Category/Grp/TotalComplex.lean`. Related direct checks also passed for `StacksCore/Algebra/Homology/HomotopyCategory/DegreewiseSplit.lean`, `ShiftSequence.lean`, and `StacksCore/CategoryTheory/Abelian/DeltaFunctor/Effaceable.lean`. These checks used already-present import artifacts and did not ask Lake to build dependencies.

Six additional candidate owners containing the free-abelian-group migration passed direct single-file checks:

- `StacksFrontier/GroupTheory/CharacterTwistedFreeAbelianGroup.lean`
- `StacksFrontier/KTheory/Grothendieck/Defs.lean`
- `StacksFrontier/KTheory/Grothendieck/PID.lean`
- `StacksFrontier/KTheory/SerreQuotient.lean`
- `StacksFrontier/EgaSgaIndex/SGA4/ExposeI.lean`
- `StacksFrontier/Topology/Sheaves/Cohomology/Cech/ChainHomotopy.lean`

Along with the checks listed above and the separately documented `IntegralComplexFlatness.lean` check, the candidate now has 44 distinct successful direct `lake env lean FILE.lean` checks. Each used existing import artifacts; they do not establish that Lake can build missing dependencies or that the full Stacks package compiles.

## Additional focused owner checks

Four additional direct file checks passed with the candidate's existing import artifacts:

- `StacksFrontier/AlgebraicGeometry/Adequate/HigherExtsBase/AdequateCategory.lean`
- `StacksFrontier/AlgebraicGeometry/Adequate/HigherExtsBase/Biproducts.lean`
- `StacksFrontier/AlgebraicGeometry/Adequate/HigherExtsBase/Coreflection.lean`
- `StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/Regular/Ideal.lean`

Their four named Lake targets also passed individually. Ten further owner targets on the `AdequatorVanishing` dependency chain passed individually: `StacksFrontier.Algebra.Module.Adequate.Splitting` (`[8214/8215]`, 117s), `StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.Extensions` (`[8230/8231]`, 82s), `StacksFrontier.Algebra.Module.Adequate.Splitting06V7Large` (`[8232/8233]`, 98s), `StacksFrontier.Algebra.Module.Adequate.SplittingRepresentabilityDomain` (`[8236/8237]`, 96s), `StacksFrontier.Algebra.Module.Adequate.Splitting06V7Domain` (`[8248/8249]`, 128s), `StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingOnCofinalCoverings` (`[4804/4805]`, 191s after the API repair recorded below), `StacksFrontier.AlgebraicGeometry.Descent.Module.Amitsur` (`[4038/4039]`, 52s), `StacksFrontier.AlgebraicGeometry.Descent.Module.CechConerveTensor` (`[4040/4041]`, 106s), `StacksFrontier.AlgebraicGeometry.Descent.Module.AmitsurAcyclic` (`[4738/4739]`, 79s), and `StacksFrontier.AlgebraicGeometry.Topologies.AssociatedModuleBaseChangeNaturality` (`[8898/8899]`, 235s). This records 23 named owner-target successes at that checkpoint. Four subsequent focused targets are listed in the final section, bringing the currently recorded total to 27. These checks do not cover the full package or establish a complete API-error count.

The in-progress `AffineSectionsAcyclicUnconditional.lean` port changes the old `FreeAddCommGroup` carrier to Mathlib 4.36's `FreeAbelianGroup` API, consistent with the pinned [Mathlib construction source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeAbelianGroup/Basic.lean). That target is still unverified: its direct dependency `AdequatorVanishing.olean` is absent, and no broad dependency build was run. The API edit is recorded as a candidate migration, not as a successful target check.


## Degree-zero single-complex carrier normalization

The pinned API provides
[`ChainComplex.single₀_obj_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Single.lean#L200-L207),
which identifies the degree-zero object of a single-object complex with its carrier. The same file scopes
`backward.isDefEq.respectTransparency` around `toSingle₀Equiv` and related lemmas
([source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Single.lean#L225-L244)).
Mathlib's
[`pOpcycles_singleObjOpcyclesSelfIso_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SingleHomology.lean#L125-L132)
is the canonical projection identity for this case.

In the Stacks candidate's `resolutionOfExact` proof, directly rewriting
`single₀_obj_zero` inside the composite involving `pOpcycles` creates a dependent rewrite motive
that is not type-correct. Rewriting the composition first also leaves the source of the single
complex's `pOpcycles` hidden behind its degree-zero carrier. The verified adaptation is to eliminate
the carrier equality at that proof boundary:

```lean
set_option backward.isDefEq.respectTransparency false in
private noncomputable def resolutionOfExact ... := by
  ...
  rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  cases ChainComplex.single₀_obj_zero (K.opcycles 0)
  rw [...]
```

The option is scoped to the private definition. In the exact owner check, dependent equality
elimination and this local transparency scope were both required: omitting the option left the
following composition rewrite unable to see the degree-zero carrier equality. This is an elaboration
adaptation around the existing Mathlib declarations, not a Mathlib API rename.

### Focused validation

The modified candidate owner passed this direct check against the pinned dependencies and existing
import artifacts:

```bash
lake env lean StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/IntegralComplexFlatness.lean
```

`git diff --check -- StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/IntegralComplexFlatness.lean`
also passed. No dependency closure or package-wide build was run for this check.

## Injective-resolution descent component

Mathlib 4.36 provides
[`InjectiveResolution.desc_commutes_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Injective/Resolution.lean#L103-L114),
whose component equation is
`J.ι.f 0 ≫ (InjectiveResolution.desc f I J).f 0 = f ≫ I.ι.f 0`.
In the candidate's `StacksFrontier.Homology.DerivedIndexing.Basic`, the
`InjectiveResolution.Hom` field states the same square with the right side written as the
degree-zero component of `CochainComplex.single₀.map f`. The previous `by simp` proof no
longer closed this field under the pinned environment. Reuse the canonical theorem and normalize
that component with its simp lemma:

```lean
ι_f_zero_comp_hom_f_zero := by
  simpa using InjectiveResolution.desc_commutes_zero f _ _
```

This keeps the existing morphism and hypotheses unchanged; it makes the descent compatibility
explicit at the field boundary.

### Focused validation

The modified `DerivedIndexing/Basic.lean` passed both a direct file check and its focused Lake
target build. The downstream `SectionsEpi.lean` and the `AdequateFunctors/Kernels.lean` prerequisite
also passed direct file checks and focused target builds. The direct checks used existing import
artifacts; the Lake builds compiled only their named owner targets.

## Discrete exact-colimit instance search

In `StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.Colimits`, a direct
`lake env lean` check passed, but the focused Lake target timed out while synthesizing
`HasColimitsOfShape (Discrete ι)` for the underlying additive presheaf category. The failure
occurred in `HasExactColimitsOfShape.domain_of_functor`, whose pinned Mathlib declaration
requires colimits of shape `J` in both the source and target categories:

- [Pinned `domain_of_functor` declaration](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasExactLimitsOfShape.lean#L67-L75)
- [Pinned functor-category colimit instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/Basic.lean#L171-L176)
- [Pinned function-form coproduct abbreviation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L485-L490)

Before transporting exactness, provide the coproducts of the underlying additive presheaf category
explicitly:

```lean
let _ : HasCoproducts.{max u v w}
    (((CommAlgCat.{max u v} A)ᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{max u v w}) :=
  fun _ => functorCategoryHasColimitsOfShape
```

This uses Mathlib's function-form `HasCoproducts` and its functor-category colimit construction.
The same instance shape already appears in the sibling Stacks owner
`DomainCokernelToExtension`. No heartbeat limit was raised.

### Focused validation

After adding the explicit instance, the exact target passed:

```bash
lake build StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.Colimits
```

The check compiled this owner target; the rest of the Lake dependency graph came from existing
artifacts. This case also shows why the earlier direct `lake env lean` pass alone was not enough
to validate the target's Lake setup.


## Four subsequent focused owner targets

After the 23-target checkpoint above, these four named Lake targets passed individually:

```bash
lake build StacksFrontier.Homology.CompositeCollapse
lake build StacksFrontier.AlgebraicGeometry.Adequate.AdequateFunctors.Descent
lake build StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparisonDef
lake build StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
```

This brings the recorded count to 27 named owner-target successes. These targets were built individually against the pinned dependencies; existing dependency artifacts were reused. The count is not an exhaustive build or an API-error inventory. `AcyclicityAndBoundedBelow` subsequently passed as a focused owner target; the later checks are recorded below.


## `Set.image_congr'` removed the set-equality argument

The Stacks base source calls `Set.image_congr' rfl (fun x => ...)` in `FlatQuotient.lean`. That call matches the older Mathlib API at commit [`6b934b0b2183659763bd0716608b0d4dd9a81cb4`](https://github.com/leanprover-community/mathlib4/blob/6b934b0b2183659763bd0716608b0d4dd9a81cb4/Mathlib/Data/Set/Image.lean#L217-L221), where `image_congr'` takes both `hs : s = t` and a pointwise equality proof.

At the workbench pin [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Image.lean#L218-L220), the theorem has a single set parameter and takes only `h : ∀ x, f x = g x`. The port therefore removes the obsolete `rfl` argument:

```lean
refine congrArg _ (Set.image_congr' fun x => ?_)
simp
```

This is a signature change, not a change to the base-change argument. The first focused Lake build identified the mismatch at `FlatQuotient.lean:179`; after this one-line adaptation, `lake build StacksFrontier.RingTheory.Koszul.FlatQuotient` passed in 116 seconds (`[8376/8377]`, build completed successfully).

## Three further focused owner targets

The following named targets also passed individually after the 27-target checkpoint:

```bash
lake build StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.AcyclicityAndBoundedBelow
lake build StacksFrontier.Cotangent.CohomologyPresheaf.SiteSectionsComparison
lake build StacksFrontier.RingTheory.Koszul.FlatQuotient
```

`AcyclicityAndBoundedBelow` completed in 789 seconds, `SiteSectionsComparison` in 163 seconds, and the repaired `FlatQuotient` in 116 seconds. This brings the recorded total to 30 named owner-target successes. These remain focused checks; they do not establish full Stacks coverage or a complete API-error count.
