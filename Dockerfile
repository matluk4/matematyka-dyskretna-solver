# Etap 1: Budowanie aplikacji .NET 10 + Z3.Multiplatform
FROM mcr.microsoft.com/dotnet/sdk:10.0 AS build
WORKDIR /src

COPY DiscreteMathSolver.csproj ./
RUN dotnet restore DiscreteMathSolver.csproj -r linux-x64

COPY . ./
RUN dotnet publish DiscreteMathSolver.csproj -c Release -r linux-x64 --self-contained false --no-restore -o /app/publish

# Etap 2: Lekki obraz uruchomieniowy ASP.NET Core 10
FROM mcr.microsoft.com/dotnet/aspnet:10.0 AS runtime
WORKDIR /app

# libgomp1 jest wymagane przez natywną bibliotekę libz3.so na Linuxie
RUN apt-get update \
    && apt-get install -y --no-install-recommends libgomp1 \
    && rm -rf /var/lib/apt/lists/*

COPY --from=build /app/publish ./

ENV ASPNETCORE_ENVIRONMENT=Production
ENV PORT=10000
EXPOSE 10000

ENTRYPOINT ["dotnet", "DiscreteMathSolver.dll"]
